#!/usr/bin/env python3
"""
Gomoku15-31 Threat-Space Forced-Corridor + Exact Cost-DP Repair Engine.
- Uses v295_dfpn_vct for ultra-fast full-board threat-space corridor discovery (ALL 225 White replies!).
- Uses v298_hyper_solver for exact ply-31/ply-33 refutation and endgame exact cost DP (cost < 30).
- Runs detached, saves resumable state to corridor_state.json, updates STATUS.md every ~2 min.
- Stops automatically at 2027-01-01 00:00:00 UTC+8 (epoch 1798732800), on STOP file, or on finding a complete < 30 root candidate.
"""

import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone, timedelta

TZ8 = timezone(timedelta(hours=8))
STOP_EPOCH = 1798732800  # 2027-01-01 00:00:00 UTC+8
EXC_LIMIT = 30

ROOT = "/workspace/gomoku15-research"
RDIR = f"{ROOT}/solver/repair"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"
STATE_PATH = f"{RDIR}/corridor_state.json"
STATUS_PATH = f"{RDIR}/STATUS.md"
CAND_PATH = f"{RDIR}/CANDIDATE.json"
STOP_PATH = f"{RDIR}/STOP"

def now_str():
    return datetime.now(TZ8).strftime("%Y-%m-%d %H:%M:%S UTC+8")

def c(i):
    return chr(65 + (i % 15)) + str((i // 15) + 1)

_DIRS = ((0, 1), (1, 0), (1, 1), (1, -1))

def has_five(stones):
    s_set = set(stones)
    for s in s_set:
        r, col = divmod(s, 15)
        for dr, dc in _DIRS:
            ok = True
            for k in range(1, 5):
                nr, nc = r + dr * k, col + dc * k
                if not (0 <= nr < 15 and 0 <= nc < 15 and (nr * 15 + nc) in s_set):
                    ok = False
                    break
            if ok:
                return True
    return False


def near_k(stones, occ, k=2):
    res = set()
    for s in stones:
        r0, c0 = divmod(s, 15)
        for dr in range(-k, k + 1):
            for dc in range(-k, k + 1):
                r, cc = r0 + dr, c0 + dc
                if 0 <= r < 15 and 0 <= cc < 15:
                    idx = r * 15 + cc
                    if idx not in occ:
                        res.add(idx)
    return sorted(res)

def run_v295(B, W, turn, rem, sec=1, tt_bits=18, maxnodes=3_000_000):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--rem-ply", str(rem), "--tt-bits", str(tt_bits),
           "--max-sec", str(sec), "--maxnodes", str(maxnodes)]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec + 8)
        out = p.stdout.strip()
        line = out.splitlines()[-1] if out else ""
        if "STATUS=PROVED" in line or "pn=0 " in line:
            return "PROVED", line
        if "STATUS=DISPROVED" in line or "STATUS=BOUNDED_FAIL" in line or "dn=0 " in line:
            return "DISPROVED", line
        return "OPEN", line
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

def run_v298(B, W, turn, h, sec=15, tt_bits=19, maxnodes=25_000_000):
    cmd = [V298, "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--horizon", str(h), "--tt-bits", str(tt_bits),
           "--maxnodes", str(maxnodes)]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec)
        out = p.stdout.strip()
        if "answer=TRUE" in out:
            return "TRUE", out
        if "answer=FALSE" in out:
            return "FALSE", out
        return "UNK", out
    except subprocess.TimeoutExpired:
        return "TIMEOUT", f"TIMEOUT({sec}s)"

def _memo_update(memo, key, lb=None, ub=None, move=None):
    entry = memo.get(key)
    if entry is None:
        entry = {"lb": 0, "ub": None, "move": None}
        memo[key] = entry
    if lb is not None and lb > entry["lb"]:
        entry["lb"] = lb
    if ub is not None and (entry["ub"] is None or ub < entry["ub"]):
        entry["ub"] = ub
        entry["move"] = move
    return entry

def exact_endgame_bounds(B, W, H, limit, depth=0, memo=None):
    """Exact full-board cost DP returning proven interval bounds (lb, ub, move).

    Invariants:
      - lb is an int >= 0 with proven true_cost(B, W, H) >= lb.
      - ub is either None or an int >= lb with proven true_cost(B, W, H) <= ub
        witnessed by move.
      - When lb == ub, the exact minimum cost is proven.
    """
    if memo is None:
        memo = {}
    key = (frozenset(B), frozenset(W), H)
    entry = memo.get(key)
    c_lb = entry["lb"] if entry is not None else 0
    c_ub = entry["ub"] if entry is not None else None
    c_move = entry["move"] if entry is not None else None

    if H <= 0 or H % 2 == 0:
        raise ValueError(f"Expected odd H >= 1, got {H}")
    if limit <= 0:
        return (c_lb, c_ub, c_move)
    if has_five(W):
        _memo_update(memo, key, lb=limit)
        return (max(c_lb, limit), c_ub, c_move)
    if has_five(B):
        _memo_update(memo, key, lb=0, ub=0, move=None)
        return (0, 0, None)
    if c_lb >= limit:
        return (c_lb, c_ub, c_move)
    if c_ub is not None and c_lb == c_ub:
        return (c_lb, c_ub, c_move)

    lb = c_lb
    ub = c_ub
    best_move = c_move

    ans, _ = run_v298(B, W, 1, H, sec=10)
    if ans == "TRUE":
        _memo_update(memo, key, lb=0, ub=0, move=None)
        return (0, 0, None)
    if ans == "FALSE":
        lb = max(lb, 1)
        _memo_update(memo, key, lb=lb)
        if lb >= limit:
            return (lb, ub, best_move)
    if limit == 1:
        return (lb, ub, best_move)
    if H == 1:
        a3, _ = run_v298(B, W, 1, 3, sec=5)
        if a3 == "TRUE":
            if ub is None or 1 < ub:
                ub = 1
                best_move = "LAST"
            _memo_update(memo, key, lb=lb, ub=ub, move=best_move)
            return (lb, ub, best_move)
        if a3 == "FALSE":
            lb = max(lb, limit)
            _memo_update(memo, key, lb=lb)
            return (lb, ub, best_move)
        return (lb, ub, best_move)

    had_unknown = (ans != "FALSE")
    orig_limit = limit
    search_limit = min(limit, ub) if ub is not None else limit
    if search_limit <= lb:
        return (lb, ub, best_move)

    occ = set(B) | set(W)
    empties = [i for i in range(225) if i not in occ]
    for x in empties:
        if has_five(B + [x]):
            _memo_update(memo, key, lb=0, ub=0, move=c(x))
            return (0, 0, c(x))
    with ThreadPoolExecutor(max_workers=7) as ex:
        pass_res = list(ex.map(lambda x: run_v298(B + [x], W, 1, H - 2, sec=8), empties))
    # Only drop moves proven FALSE at the PASS-gate (when search_limit <= len(empties) - 1); keep TRUE/UNK/TIMEOUT.
    pass_ok = []
    for x, (a, _) in zip(empties, pass_res):
        if a == "FALSE" and search_limit <= len(empties) - 1:
            continue
        pass_ok.append(x)

    with ThreadPoolExecutor(max_workers=7) as ex:
        p33_res = list(ex.map(lambda x: run_v298(B + [x], W, 2, H + 1, sec=15), pass_ok))
    p33_ok = []
    for x, (a, _) in zip(pass_ok, p33_res):
        if a == "TRUE":
            p33_ok.append(x)
        elif a != "FALSE":
            # Never drop an unresolved Black move as refuted.
            had_unknown = True

    for x in p33_ok:
        cur_limit = search_limit
        if cur_limit <= lb:
            break
        rem = [y for y in empties if y != x]
        with ThreadPoolExecutor(max_workers=7) as ex:
            y_res = list(ex.map(lambda y: run_v298(B + [x], W + [y], 1, H - 2, sec=8), rem))
        refuted_ys = []
        unknown_ys = []
        for y, (a, _) in zip(rem, y_res):
            if a == "FALSE":
                refuted_ys.append(y)
            elif a != "TRUE":
                unknown_ys.append(y)
        # Only proven-FALSE White replies count toward the exception cutoff.
        if len(refuted_ys) >= cur_limit:
            continue
        if unknown_ys:
            # Unresolved White replies cannot be counted as exceptions and prevent proving SOLVED.
            had_unknown = True
            continue
        total_lb = 0
        total_ub = 0
        move_had_unknown = False
        move_refuted = False
        n_ref = len(refuted_ys)
        for idx, y in enumerate(refuted_ys):
            rem_after = n_ref - 1 - idx
            # Each remaining refuted reply has proven cost >= 1.
            # Prune only when proven LOWER bounds reach cur_limit.
            sub_limit = cur_limit - total_lb - rem_after
            if sub_limit <= 0:
                move_refuted = True
                break
            sub_lb, sub_ub, _ = exact_endgame_bounds(B + [x], W + [y], H - 2, sub_limit, depth + 1, memo=memo)
            eff_lb = max(sub_lb, 1)
            total_lb += eff_lb
            if total_lb + rem_after >= cur_limit:
                move_refuted = True
                break
            if sub_ub is None:
                total_ub = None
                move_had_unknown = True
                break
            if total_ub is not None:
                total_ub += sub_ub
                if sub_lb < sub_ub:
                    move_had_unknown = True
        if move_refuted:
            continue
        if total_ub is not None and total_ub < cur_limit:
            if ub is None or total_ub < ub:
                ub = total_ub
                best_move = c(x)
            search_limit = ub
            _memo_update(memo, key, lb=lb, ub=ub, move=best_move)
            if total_ub == 0:
                _memo_update(memo, key, lb=0, ub=0, move=best_move)
                return (0, 0, best_move)
            if move_had_unknown:
                had_unknown = True
        else:
            had_unknown = True

    if not had_unknown:
        if ub is not None and ub < orig_limit:
            lb = max(lb, ub)
        else:
            lb = max(lb, orig_limit)
    _memo_update(memo, key, lb=lb, ub=ub, move=best_move)
    return (lb, ub, best_move)

def exact_endgame_cost(B, W, H, limit, depth=0, memo=None):
    """Exact full-board cost DP for ply >= 19 (H <= 13).

    Returns a 3-tuple:
      - ("SOLVED", cost, move) only if exact minimal cost (lb == ub < limit) is proven
      - ("UPPER_BOUND", (lb, ub), move) if a strategy with ub < limit is found while lb < ub
      - ("LOWER_BOUND", None, None) only if proven lb >= limit
      - ("UNKNOWN", None, None) if lb < limit and no strategy with ub < limit was found
    """
    lb, ub, move = exact_endgame_bounds(B, W, H, limit, depth=depth, memo=memo)
    if lb >= limit:
        return ("LOWER_BOUND", None, None)
    if ub is not None and ub < limit:
        if lb == ub:
            return ("SOLVED", ub, move)
        return ("UPPER_BOUND", (lb, ub), move)
    return ("UNKNOWN", None, None)

class CorridorEngine:
    def __init__(self):
        self.nodes = {}
        self.roots = []
        self.stats = {"expanded": 0, "proved0": 0, "solved_lt30": 0, "dead": 0, "start_time": time.time()}
        self.last_status_ts = 0
        if os.path.exists(STATE_PATH):
            with open(STATE_PATH) as f:
                data = json.load(f)
            self.nodes = data["nodes"]
            self.roots = data["roots"]
            self.stats = data.get("stats", self.stats)
            print(f"[{now_str()}] Resumed {len(self.nodes)} nodes from {STATE_PATH}", flush=True)
        else:
            self.seed()

    def add_black_node(self, nid, B, W, parent_move_id=None, depth_pen=0):
        if nid in self.nodes:
            return nid
        ply = len(B) + len(W) + 1
        self.nodes[nid] = {
            "id": nid, "kind": "BLACK", "B": B, "W": W, "ply": ply, "H31": 32 - ply,
            "parent": parent_move_id, "children": [], "status": "PENDING",
            "cost": None, "cost_lb": 0, "best_move": None, "depth_pen": depth_pen,
            "incomplete_expansion": False, "note": ""
        }
        return nid

    def add_move_node(self, mid, parent_bid, x, B, W, open_ys):
        if mid in self.nodes:
            return mid
        ply = len(B) + len(W) + 1  # White's ply
        self.nodes[mid] = {
            "id": mid, "kind": "MOVE", "x": x, "x_coord": c(x), "B": B, "W": W, "ply": ply,
            "parent": parent_bid, "children": [], "open_ys": open_ys,
            "status": "OPEN", "cost": None, "cost_lb": 0, "note": f"open={len(open_ys)}"
        }
        self.nodes[parent_bid]["children"].append(mid)
        for y in open_ys:
            cid = f"{mid}__W_{c(y)}"
            self.add_black_node(cid, B, W + [y], parent_move_id=mid, depth_pen=self.nodes[parent_bid]["depth_pen"] + len(open_ys) - 1)
            self.nodes[mid]["children"].append(cid)
        return mid

    def seed(self):
        # Seed Lean-certified roots from after02 (H8/I9)
        seeds = [
            ("alternative08", [112, 126, 141, 113], [128, 98, 143, 111], 0),
            ("after08",       [112, 126, 141, 158], [128, 98, 143, 97],  1),
            ("after06",       [112, 126, 141],      [128, 98, 143],      2),
            ("after04",       [112, 126],           [128, 98],           3),
        ]
        for nid, B, W, pen in seeds:
            self.add_black_node(nid, B, W, parent_move_id=None, depth_pen=pen)
            self.roots.append(nid)
        self.save()

    def save(self):
        tmp = STATE_PATH + ".tmp"
        with open(tmp, "w") as f:
            json.dump({"roots": self.roots, "nodes": self.nodes, "stats": self.stats}, f)
        os.replace(tmp, STATE_PATH)

    def _node_lb(self, n):
        if n["status"] == "DEAD":
            return EXC_LIMIT
        if n.get("cost_lb") is not None:
            return n["cost_lb"]
        return 0

    def _has_pending(self, nid):
        n = self.nodes[nid]
        if n["status"] == "PENDING":
            return True
        if n["status"] in ("DEAD", "PRUNED", "UNKNOWN"):
            return False
        return any(self._has_pending(cid) for cid in n.get("children", []))

    def propagate(self, nid):
        start = self.nodes[nid]
        if start["kind"] == "BLACK":
            if start["status"] == "DEAD":
                start["cost_lb"] = EXC_LIMIT
            if (
                start["status"] == "SOLVED"
                and nid in self.roots
                and start["cost"] is not None
                and start["cost"] < EXC_LIMIT
            ):
                self.record_candidate(nid)
            cur = start["parent"]
        else:
            cur = nid
        while cur is not None:
            n = self.nodes[cur]
            if n["status"] == "PRUNED":
                break
            if n["kind"] == "MOVE":
                # AND node: prune only when proven lower bounds reach EXC_LIMIT;
                # solve when proven upper bounds sum to < EXC_LIMIT.
                any_dead = False
                any_open = False
                all_have_ub = len(n["children"]) > 0
                lb_sum = 0
                ub_sum = 0
                for cid in n["children"]:
                    cn = self.nodes[cid]
                    if cn["status"] == "DEAD":
                        any_dead = True
                        lb_sum = EXC_LIMIT
                        all_have_ub = False
                        break
                    c_lb = self._node_lb(cn)
                    lb_sum += c_lb
                    if cn.get("cost") is not None:
                        ub_sum += cn["cost"]
                    else:
                        all_have_ub = False
                    if cn["status"] in ("PENDING", "OPEN", "EXPANDED"):
                        any_open = True
                    elif cn["status"] == "SOLVED" and cn.get("children") and self._has_pending(cid):
                        any_open = True
                n["cost_lb"] = EXC_LIMIT if (any_dead or lb_sum >= EXC_LIMIT) else lb_sum
                n["cost"] = ub_sum if all_have_ub else None
                if any_dead or lb_sum >= EXC_LIMIT:
                    n["status"] = "DEAD"
                    n["note"] = f"pruned (dead child or lb_sum={lb_sum}>={EXC_LIMIT})"
                    self.prune_subtree(cur)
                elif all_have_ub and ub_sum < EXC_LIMIT:
                    n["status"] = "SOLVED"
                    n["note"] = f"SOLVED cost={ub_sum} (lb={lb_sum})"
                elif not any_open:
                    n["status"] = "UNKNOWN"
                    n["note"] = f"unresolved (lb={lb_sum}, ub={ub_sum if all_have_ub else 'None'})"
                else:
                    n["status"] = "OPEN"
                    n["note"] = f"open (lb={lb_sum}, ub={ub_sum if all_have_ub else 'None'})"
                cur = n["parent"]
            else:
                # BLACK (OR) node: keep cheaper alternatives available until the combined root budget
                # is satisfied or alternatives are excluded by proven lower bounds.
                best = None
                all_dead = len(n["children"]) > 0
                all_terminal = len(n["children"]) > 0
                child_lbs = []
                for mid in n["children"]:
                    mn = self.nodes[mid]
                    m_lb = self._node_lb(mn)
                    child_lbs.append(m_lb)
                    if mn["status"] == "SOLVED" and mn.get("cost") is not None and mn["cost"] < EXC_LIMIT:
                        if best is None or mn["cost"] < best[0]:
                            best = (mn["cost"], mn["x_coord"])
                    if mn["status"] != "DEAD":
                        all_dead = False
                    if mn["status"] not in ("DEAD", "UNKNOWN") and not (
                        mn["status"] == "SOLVED" and m_lb == mn.get("cost")
                    ):
                        all_terminal = False
                if n.get("incomplete_expansion", False) or not child_lbs:
                    n["cost_lb"] = n.get("cost_lb", 0) or 0
                else:
                    n["cost_lb"] = min(child_lbs)

                if best is not None:
                    n["status"] = "SOLVED"
                    n["cost"] = best[0]
                    n["best_move"] = best[1]
                    n["note"] = f"SOLVED cost={best[0]} (lb={n['cost_lb']}) via {best[1]}"
                    if cur in self.roots:
                        self.prune_other_children(cur, best[1])
                        self.record_candidate(cur)
                    elif best[0] == 0:
                        self.prune_other_children(cur, best[1])
                    else:
                        self.prune_dominated_children(cur, best[1], best[0])
                elif all_dead:
                    if n.get("incomplete_expansion", False):
                        n["status"] = "UNKNOWN"
                        n["note"] = "all shortlisted moves dead (unresolved/unexpanded alternatives remain)"
                    else:
                        n["status"] = "DEAD"
                        n["cost_lb"] = EXC_LIMIT
                        n["note"] = "all expanded moves dead"
                elif all_terminal:
                    n["status"] = "UNKNOWN"
                    n["note"] = "all expanded moves dead or unknown"
                cur = n["parent"]

    def prune_subtree(self, nid):
        for cid in self.nodes[nid].get("children", []):
            cn = self.nodes[cid]
            if cn["status"] in ("PENDING", "OPEN", "EXPANDED"):
                cn["status"] = "PRUNED"
                self.prune_subtree(cid)
            elif cn["status"] == "SOLVED":
                self.prune_subtree(cid)

    def prune_other_children(self, bid, win_coord):
        for mid in self.nodes[bid].get("children", []):
            mn = self.nodes[mid]
            if mn["x_coord"] != win_coord and mn["status"] not in ("DEAD", "PRUNED"):
                if mn["status"] != "SOLVED":
                    mn["status"] = "PRUNED"
                self.prune_subtree(mid)

    def prune_dominated_children(self, bid, win_coord, best_ub):
        for mid in self.nodes[bid].get("children", []):
            mn = self.nodes[mid]
            if mn["x_coord"] != win_coord and mn["status"] not in ("DEAD", "PRUNED"):
                if self._node_lb(mn) >= best_ub:
                    if mn["status"] != "SOLVED":
                        mn["status"] = "PRUNED"
                    self.prune_subtree(mid)

    def record_candidate(self, root_id):
        n = self.nodes[root_id]
        cand = {"time": now_str(), "root": root_id, "cost": n["cost"], "best_move": n["best_move"]}
        with open(CAND_PATH, "w") as f:
            json.dump(cand, f, indent=2)
        print(f"\n*** CANDIDATE FOUND!! root={root_id} cost={n['cost']} via {n['best_move']} ***\n", flush=True)

    def pick_next(self):
        # Pick highest-priority PENDING BLACK node:
        # 1. Lowest depth_pen (tightest forced corridors: 1-open before 2-open!)
        # 2. Highest ply (deepest first, so we quickly reach ply 17/19 and prove or refute!)
        cands = [n for n in self.nodes.values() if n["kind"] == "BLACK" and n["status"] == "PENDING"]
        if not cands:
            return None
        cands.sort(key=lambda n: (n["depth_pen"], -n["ply"], n["id"]))
        return cands[0]

    def process_node(self, n):
        nid = n["id"]
        B, W, ply, H = n["B"], n["W"], n["ply"], n["H31"]
        t0 = time.time()
        print(f"[{now_str()}] Expanding {nid} (ply={ply}, H31={H}, pen={n['depth_pen']})", flush=True)

        # Terminal five-in-a-row guard (matches Gomoku/Rules.lean: ¬ Five w ∧ (Five b ∨ ...))
        if has_five(W):
            n["status"] = "DEAD"
            n["cost_lb"] = EXC_LIMIT
            n["note"] = "terminal: White already has five"
            self.stats["dead"] += 1
            print("  -> DEAD (White already has five)", flush=True)
            self.propagate(nid)
            return
        if has_five(B):
            n["status"] = "SOLVED"
            n["cost"] = 0
            n["cost_lb"] = 0
            n["note"] = "terminal: Black already has five"
            self.stats["proved0"] += 1
            print("  -> SOLVED (Black already has five, cost=0)", flush=True)
            self.propagate(nid)
            return

        # Step A: Quick v295 ply-31 proof check (sec=5)
        st, line = run_v295(B, W, 1, H, sec=5)
        if st == "PROVED":
            n["status"] = "SOLVED"
            n["cost"] = 0
            n["cost_lb"] = 0
            n["note"] = f"v295 PROVED ply-31 ({time.time()-t0:.1f}s)"
            self.stats["proved0"] += 1
            print(f"  -> PROVED ply-31 (cost=0)! {line}", flush=True)
            self.propagate(nid)
            return

        # Step B: If ply >= 19 (H <= 13), run EXACT full-board endgame cost DP!
        if ply >= 19:
            ans33, out33 = run_v298(B, W, 1, H + 2, sec=25)
            if ans33 == "FALSE":
                n["status"] = "DEAD"
                n["cost_lb"] = EXC_LIMIT
                n["note"] = "v298 FALSE at ply-33"
                self.stats["dead"] += 1
                print(f"  -> DEAD (v298 FALSE at H33={H+2})", flush=True)
                self.propagate(nid)
                return
            eg_status, eg_cost, eg_move = exact_endgame_cost(B, W, H, EXC_LIMIT)
            if eg_status == "SOLVED":
                n["status"] = "SOLVED"
                n["cost"] = eg_cost
                n["cost_lb"] = eg_cost
                n["best_move"] = eg_move
                n["note"] = f"EXACT endgame cost={eg_cost} via {eg_move}"
                self.stats["solved_lt30"] += 1
                print(f"  -> *** SOLVED ENDGAME cost={eg_cost} via {eg_move}! ***", flush=True)
                self.propagate(nid)
                return
            elif eg_status == "UPPER_BOUND":
                eg_lb, eg_ub = eg_cost
                n["status"] = "SOLVED"
                n["cost"] = eg_ub
                n["cost_lb"] = eg_lb
                n["best_move"] = eg_move
                n["note"] = f"UPPER_BOUND endgame cost in [{eg_lb}, {eg_ub}] via {eg_move} (cheaper lines unresolved)"
                self.stats["solved_lt30"] += 1
                print(f"  -> *** UPPER_BOUND ENDGAME cost in [{eg_lb}, {eg_ub}] via {eg_move}! ***", flush=True)
                self.propagate(nid)
                return
            elif eg_status == "LOWER_BOUND":
                n["status"] = "DEAD"
                n["cost_lb"] = EXC_LIMIT
                n["note"] = f"exact endgame cost >= {EXC_LIMIT}"
                self.stats["dead"] += 1
                print(f"  -> DEAD (exact endgame cost >= {EXC_LIMIT})", flush=True)
                self.propagate(nid)
                return
            else:
                n["status"] = "UNKNOWN"
                n["note"] = "exact endgame search incomplete (TIMEOUT/UNK)"
                self.stats["unknown"] = self.stats.get("unknown", 0) + 1
                print(f"  -> UNKNOWN (exact endgame search incomplete: TIMEOUT/UNK)", flush=True)
                self.propagate(nid)
                return

        # Step C: Corridor expansion (ply <= 17):
        # 1. If ply >= 15, quick v298 ply-33 refutation check (sec=8)
        if ply >= 15:
            ans33, _ = run_v298(B, W, 1, H + 2, sec=8)
            if ans33 == "FALSE":
                n["status"] = "DEAD"
                n["cost_lb"] = EXC_LIMIT
                n["note"] = f"v298 FALSE at H33={H+2}"
                self.stats["dead"] += 1
                print(f"  -> DEAD (v298 FALSE at H33={H+2})", flush=True)
                self.propagate(nid)
                return

        occ = set(B) | set(W)
        all_empties = [i for i in range(225) if i not in occ]
        cands = near_k(occ, occ, k=2)
        # Note: Do NOT exclude mainline moves (such as I8 after after08) based on unverified
        # hypotheses; near2 + v295 PASS-gate + shortlist truncation are heuristic filters,
        # so any node expanded via Step C records incomplete_expansion=True whenever any
        # legal move is omitted or unresolved.

        # PASS-gate via v295 (turn=1, rem=H-2, sec=1)
        pass_ok = []
        pass_unresolved = 0
        with ThreadPoolExecutor(max_workers=7) as ex:
            for x, (st_p, _) in zip(cands, ex.map(lambda x: run_v295(B + [x], W, 1, H - 2, sec=1), cands)):
                if st_p == "PROVED":
                    pass_ok.append(x)
                elif st_p != "DISPROVED":
                    pass_unresolved += 1

        if not pass_ok:
            n["status"] = "UNKNOWN"
            n["incomplete_expansion"] = True
            n["note"] = "no near2 move passed ply-31 PASS-gate (heuristic/timeout, not a refutation)"
            self.stats["unknown"] = self.stats.get("unknown", 0) + 1
            print(f"  -> UNKNOWN (0/{len(cands)} passed near2 PASS-gate)", flush=True)
            self.propagate(nid)
            return

        # For each PASS-winning move, count open White replies across ALL empty squares!
        move_open = []
        for x in pass_ok:
            occ_x = occ | {x}
            emp_x = [i for i in range(225) if i not in occ_x]
            with ThreadPoolExecutor(max_workers=7) as ex:
                open_ys = [y for y, (st_y, _) in zip(emp_x, ex.map(lambda y: run_v295(B + [x], W + [y], 1, H - 2, sec=1), emp_x)) if st_y != "PROVED"]
            if len(open_ys) == 0:
                # ZERO-EXCEPTION PLY-31 WIN!!
                n["status"] = "SOLVED"
                n["cost"] = 0
                n["cost_lb"] = 0
                n["best_move"] = c(x)
                n["note"] = f"FULL-BOARD 0-open ply-31 WIN via {c(x)}!"
                self.stats["proved0"] += 1
                print(f"  -> *** FULL-BOARD PLY-31 WIN (cost=0) via B:{c(x)}! ***", flush=True)
                self.propagate(nid)
                return
            # Re-verify open_ys with slightly longer v295 (sec=3) if len <= 4 so we don't chase easily-proved replies!
            if len(open_ys) <= 4:
                still_open = []
                with ThreadPoolExecutor(max_workers=7) as ex:
                    for y, (st_y, _) in zip(open_ys, ex.map(lambda y: run_v295(B + [x], W + [y], 1, H - 2, sec=3), open_ys)):
                        if st_y != "PROVED":
                            still_open.append(y)
                open_ys = still_open
                if len(open_ys) == 0:
                    n["status"] = "SOLVED"
                    n["cost"] = 0
                    n["cost_lb"] = 0
                    n["best_move"] = c(x)
                    n["note"] = f"FULL-BOARD 0-open ply-31 WIN (3s) via {c(x)}!"
                    self.stats["proved0"] += 1
                    print(f"  -> *** FULL-BOARD PLY-31 WIN (cost=0, 3s) via B:{c(x)}! ***", flush=True)
                    self.propagate(nid)
                    return
            move_open.append((len(open_ys), x, open_ys))

        move_open.sort()
        # Keep tightest corridors: all with open <= 2 (up to 6 moves), or top 3 with open <= 6
        kept = [m for m in move_open if m[0] <= 2][:6]
        if not kept:
            kept = [m for m in move_open if m[0] <= 6][:3]

        n["incomplete_expansion"] = (
            len(cands) < len(all_empties)
            or pass_unresolved > 0
            or len(kept) < len(all_empties)
        )
        n["status"] = "EXPANDED"
        self.stats["expanded"] += 1
        summary = ", ".join(f"{c(x)}:{cnt}" for cnt, x, _ in move_open[:8])
        n["note"] = f"pass={len(pass_ok)} top=[{summary}]"
        print(f"  -> Expanded ({time.time()-t0:.1f}s): pass={len(pass_ok)}/{len(cands)}, keeping {len(kept)}: {summary}", flush=True)

        if not kept:
            n["status"] = "UNKNOWN"
            n["note"] += " (all >6 open; not a refutation)"
            self.stats["unknown"] = self.stats.get("unknown", 0) + 1
            self.propagate(nid)
            return

        for cnt, x, open_ys in kept:
            mid = f"{nid}__B_{c(x)}"
            self.add_move_node(mid, nid, x, B + [x], W, open_ys)

    def write_status(self):
        counts = {}
        for n in self.nodes.values():
            if n["kind"] == "BLACK":
                counts[n["status"]] = counts.get(n["status"], 0) + 1
        root_lines = []
        for r in self.roots:
            rn = self.nodes[r]
            root_lines.append(f"- `{r}` (ply {rn['ply']}): status=`{rn['status']}`, cost=`{rn['cost']}`, note: {rn['note']}")
        cand_txt = "NONE"
        if os.path.exists(CAND_PATH):
            with open(CAND_PATH) as f:
                cand_txt = f.read().strip()
        txt = f"""# Repair Campaign Status

Last updated: {now_str()}
Phase: Threat-Space Forced-Corridor + Exact Endgame Cost-DP Explorer (`corridor_engine.py`)
Running processes: `corridor_engine.py` (PID {os.getpid()}, detached, log: `solver/repair/corridor_engine.log`, 7 workers, auto-stops 2027-01-01 00:00 UTC+8)

## Prior Scan Hypothesis (Unverified — Superseded)
- Earlier notes claimed ply 11..31 had minimum cost 30 and any reduction must branch at ply 9 or earlier. That is an unverified search hypothesis (not an established lower bound): original per-scan outputs were not preserved, and pre-fix cost-DP code could turn timeouts into false `>= 30` bounds.

## Corridor Explorer Live Progress (Solver-Only)
- BLACK nodes: {counts} (total={sum(counts.values())})
- Stats: expanded={self.stats['expanded']}, proved0={self.stats['proved0']}, solved_lt30={self.stats['solved_lt30']}, dead={self.stats['dead']}
- Roots:
{chr(10).join(root_lines)}

## Candidate Alert (`CANDIDATE.json`)
{cand_txt}

## Lean-Verified Status
- Baseline 30 exceptions/diagonal (120 total) intact. Nothing new Lean-verified yet.
"""
        with open(STATUS_PATH, "w") as f:
            f.write(txt)
        self.last_status_ts = time.time()

    def run(self):
        self.write_status()
        while True:
            if time.time() >= STOP_EPOCH:
                print(f"[{now_str()}] Reached hard deadline 2027-01-01 00:00 UTC+8. Stopping.", flush=True)
                break
            if os.path.exists(STOP_PATH):
                print(f"[{now_str()}] STOP file detected. Stopping.", flush=True)
                break
            if os.path.exists(CAND_PATH):
                print(f"[{now_str()}] CANDIDATE found! Stopping engine for verification.", flush=True)
                break
            n = self.pick_next()
            if n is None:
                print(f"[{now_str()}] Queue exhausted!", flush=True)
                break
            self.process_node(n)
            self.save()
            if time.time() - self.last_status_ts >= 90:
                self.write_status()
        self.write_status()

if __name__ == "__main__":
    CorridorEngine().run()
