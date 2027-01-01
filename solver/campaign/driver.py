#!/usr/bin/env python3
"""
Gomoku15-31 Ply-33 Persistent Campaign Driver
Goal: Find a Black strategy from after02 (H8/I9) with < 30 exceptions per diagonal,
      where every line wins by ply 33 (extra_k = 1).
Stops automatically at 2027-01-01 00:00:00 UTC+8 (epoch 1798732800) or on STOP file.
"""

import argparse
import fcntl
import json
import os
import re
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone, timedelta

TZ8 = timezone(timedelta(hours=8))
STOP_EPOCH = 1798732800  # 2027-01-01 00:00:00 UTC+8

ROOT = "/workspace/gomoku15-research"
CAMP = f"{ROOT}/solver/campaign"
STATE_PATH = f"{CAMP}/state.json"
EVENTS_PATH = f"{CAMP}/events.jsonl"
ADD_QUEUE_PATH = f"{CAMP}/add_queue.jsonl"
STATUS_PATH = f"{CAMP}/STATUS.md"
CANDIDATE_PATH = f"{CAMP}/CANDIDATE"
LOCK_PATH = f"{CAMP}/driver.lock"
PID_PATH = f"{CAMP}/driver.pid"
STOP_PATH = f"{CAMP}/STOP"
LOGS_DIR = f"{CAMP}/logs"

V295_BIN = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298_BIN = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"
MIN_EXC_BIN = f"{ROOT}/solver/min_exc_v2"

MAX_WORKERS = 7
TT_BITS = 20           # ~128-256 MB per worker => safely < 3 GB for 7 workers
V295_SEC = 900         # 15 minutes per deep DF-PN attempt
V298_SEC = 600         # 10 minutes per V298 attempt
V298_MAXNODES = 25_000_000
MIN_EXC_SEC = 300      # 5 minutes per min_exc_v2 call
MIN_EXC_NODES = 80_000_000
TARGET_PLY = 33
EXC_LIMIT = 30
MAX_SPLIT_STONES = 23

DIRS = [(0, 1), (1, 0), (1, 1), (1, -1)]


def now_str():
    return datetime.now(TZ8).strftime("%Y-%m-%d %H:%M:%S UTC+8")


def idx_to_coord(i: int) -> str:
    return chr(65 + (i % 15)) + str((i // 15) + 1)


def coord_to_idx(s: str) -> int:
    s = s.strip().upper()
    c = ord(s[0]) - 65
    r = int(s[1:]) - 1
    assert 0 <= c < 15 and 0 <= r < 15, f"Invalid coord: {s}"
    return r * 15 + c


def parse_stones(spec) -> list[int]:
    if isinstance(spec, list):
        out = []
        for x in spec:
            out.append(int(x) if isinstance(x, int) or str(x).isdigit() else coord_to_idx(str(x)))
        return out
    return [int(x) if x.strip().isdigit() else coord_to_idx(x) for x in str(spec).split(",") if x.strip()]


def has_five(stones: set[int]) -> bool:
    for s in stones:
        r, c = divmod(s, 15)
        for dr, dc in DIRS:
            ok = True
            for k in range(1, 5):
                nr, nc = r + dr * k, c + dc * k
                if not (0 <= nr < 15 and 0 <= nc < 15 and (nr * 15 + nc) in stones):
                    ok = False
                    break
            if ok:
                return True
    return False


def winning_moves_in_one(attacker: set[int], defender: set[int]) -> list[int]:
    occ = attacker | defender
    wins = []
    cand = set()
    for s in attacker:
        r, c = divmod(s, 15)
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                nr, nc = r + dr, c + dc
                if 0 <= nr < 15 and 0 <= nc < 15:
                    ni = nr * 15 + nc
                    if ni not in occ:
                        cand.add(ni)
    for m in sorted(cand):
        attacker.add(m)
        if has_five(attacker):
            wins.append(m)
        attacker.remove(m)
    return wins


def near2_empty(b: list[int], w: list[int]) -> list[int]:
    occ = set(b) | set(w)
    cand = set()
    for s in occ:
        r, c = divmod(s, 15)
        for dr in range(-2, 3):
            for dc in range(-2, 3):
                nr, nc = r + dr, c + dc
                if 0 <= nr < 15 and 0 <= nc < 15:
                    ni = nr * 15 + nc
                    if ni not in occ:
                        cand.add(ni)
    return sorted(cand)


def score_move(m: int, own: set[int], opp: set[int], recent: list[int]) -> float:
    r, c = divmod(m, 15)
    score = 0.0
    for dr, dc in DIRS:
        for side_stones, weight in ((own, 1.3), (opp, 1.0)):
            cnt = 0
            open_ends = 0
            for sign in (-1, 1):
                k = 1
                while k <= 4:
                    nr, nc = r + dr * sign * k, c + dc * sign * k
                    if 0 <= nr < 15 and 0 <= nc < 15 and (nr * 15 + nc) in side_stones:
                        cnt += 1
                        k += 1
                    else:
                        if 0 <= nr < 15 and 0 <= nc < 15 and (nr * 15 + nc) not in (own | opp):
                            open_ends += 1
                        break
            if cnt >= 4:
                score += 100000 * weight
            elif cnt == 3 and open_ends == 2:
                score += 5000 * weight
            elif cnt == 3 and open_ends == 1:
                score += 800 * weight
            elif cnt == 2 and open_ends == 2:
                score += 300 * weight
            elif cnt == 2 and open_ends == 1:
                score += 60 * weight
            elif cnt == 1 and open_ends == 2:
                score += 20 * weight
    for idx_rec, s in enumerate(recent[-4:]):
        sr, sc = divmod(s, 15)
        dist = max(abs(r - sr), abs(c - sc))
        if dist <= 1:
            score += 40 + idx_rec * 10
        elif dist == 2:
            score += 15 + idx_rec * 5
    score -= (abs(r - 7) + abs(c - 7)) * 0.5
    return score


class CampaignDriver:
    def __init__(self):
        self.lock = threading.Lock()
        self.active_procs = {}
        self.active_workers = {}
        self.stop_event = threading.Event()
        self.start_time = time.time()
        self.state = self._load_state()
        self.completed_since_start = 0

    def _load_state(self) -> dict:
        if os.path.exists(STATE_PATH):
            with open(STATE_PATH, "r") as f:
                st = json.load(f)
            for n in st["nodes"].values():
                if n["status"] == "RUNNING":
                    n["status"] = "PENDING"
            return st
        return {"created_at": now_str(), "target_ply": TARGET_PLY, "exc_limit": EXC_LIMIT, "roots": [], "nodes": {}}

    def save_state(self):
        tmp = STATE_PATH + ".tmp"
        with open(tmp, "w") as f:
            json.dump(self.state, f, indent=2)
        os.replace(tmp, STATE_PATH)

    def log_event(self, ev: dict):
        ev["ts"] = now_str()
        ev["epoch"] = round(time.time(), 2)
        with open(EVENTS_PATH, "a") as f:
            f.write(json.dumps(ev) + "\n")

    def add_node(self, node_id: str, name: str, b: list[int], w: list[int], turn: int,
                 priority: float, parent_id=None, known_true_replies=None,
                 requires_all_white_replies: bool = False, split_depth: int = 0) -> bool:
        if node_id in self.state["nodes"]:
            return False
        node = {
            "id": node_id,
            "parent_id": parent_id,
            "name": name,
            "b": list(b),
            "w": list(w),
            "turn": turn,
            "target_ply": TARGET_PLY,
            "priority": float(priority),
            "status": "PENDING",
            "proven_ply": None,
            "exc_count": None,
            "exc_status": None,
            "children": [],
            "known_true_replies": list(known_true_replies or []),
            "requires_all_white_replies": requires_all_white_replies,
            "attempts": 0,
            "last_solver": None,
            "last_info": {},
            "split_depth": split_depth,
            "updated_at": now_str(),
        }
        self.state["nodes"][node_id] = node
        if parent_id is None:
            if node_id not in self.state["roots"]:
                self.state["roots"].append(node_id)
        else:
            p = self.state["nodes"][parent_id]
            if node_id not in p["children"]:
                p["children"].append(node_id)
        return True

    def ingest_add_queue(self):
        if not os.path.exists(ADD_QUEUE_PATH):
            return
        try:
            with open(ADD_QUEUE_PATH, "r") as f:
                lines = [l.strip() for l in f if l.strip()]
            if not lines:
                return
            os.remove(ADD_QUEUE_PATH)
        except FileNotFoundError:
            return
        added = 0
        for line in lines:
            try:
                item = json.loads(line)
                ok = self.add_node(
                    node_id=item["id"],
                    name=item.get("name", item["id"]),
                    b=parse_stones(item["b"]),
                    w=parse_stones(item["w"]),
                    turn=int(item["turn"]),
                    priority=float(item.get("priority", 55)),
                    parent_id=item.get("parent_id"),
                    known_true_replies=item.get("known_true_replies"),
                    requires_all_white_replies=bool(item.get("requires_all_white_replies", False)),
                )
                if ok:
                    added += 1
            except Exception as e:
                self.log_event({"event": "add_queue_error", "error": str(e), "line": line})
        if added:
            self.save_state()
            self.log_event({"event": "ingested_add_queue", "added": added})

    def _prune_descendants(self, node_id: str, reason: str):
        node = self.state["nodes"][node_id]
        for cid in node["children"]:
            c = self.state["nodes"][cid]
            if c["status"] in ("PENDING", "SPLIT"):
                c["status"] = "PRUNED"
                c["last_info"]["pruned_reason"] = reason
                c["updated_at"] = now_str()
                self._prune_descendants(cid, reason)

    def propagate_up(self, node_id: str):
        cur_id = node_id
        while cur_id is not None:
            node = self.state["nodes"][cur_id]
            pid = node["parent_id"]
            if pid is None:
                if node["status"] == "TRUE":
                    self._handle_root_true(cur_id)
                break
            parent = self.state["nodes"][pid]
            if parent["status"] in ("TRUE", "FALSE", "PRUNED"):
                break
            child_statuses = [self.state["nodes"][cid]["status"] for cid in parent["children"]]
            if not child_statuses:
                break

            if parent["turn"] == 1:  # OR node (Black to move)
                if any(s == "TRUE" for s in child_statuses):
                    win_cid = next(cid for cid in parent["children"] if self.state["nodes"][cid]["status"] == "TRUE")
                    win_c = self.state["nodes"][win_cid]
                    parent["status"] = "TRUE"
                    parent["proven_ply"] = win_c.get("proven_ply")
                    parent["exc_count"] = win_c.get("exc_count")
                    parent["last_info"]["winning_child"] = win_cid
                    parent["updated_at"] = now_str()
                    self._prune_descendants(pid, f"parent_OR_won_via_{win_cid}")
                    self.log_event({"event": "propagate_TRUE", "node": pid, "via": win_cid})
                    cur_id = pid
                    continue
                elif all(s == "FALSE" for s in child_statuses):
                    if parent["last_info"].get("incomplete_expansion"):
                        parent["status"] = "UNKNOWN"
                        parent["updated_at"] = now_str()
                        self.log_event({"event": "propagate_UNKNOWN", "node": pid, "reason": "all_shortlisted_OR_children_FALSE"})
                        break
                    parent["status"] = "FALSE"
                    parent["updated_at"] = now_str()
                    self.log_event({"event": "propagate_FALSE", "node": pid, "reason": "all_OR_children_FALSE"})
                    cur_id = pid
                    continue
            else:  # AND node (White to move)
                if any(s == "FALSE" for s in child_statuses):
                    lose_cid = next(cid for cid in parent["children"] if self.state["nodes"][cid]["status"] == "FALSE")
                    parent["status"] = "FALSE"
                    parent["last_info"]["refuting_child"] = lose_cid
                    parent["updated_at"] = now_str()
                    self._prune_descendants(pid, f"parent_AND_refuted_by_{lose_cid}")
                    self.log_event({"event": "propagate_FALSE", "node": pid, "via": lose_cid})
                    cur_id = pid
                    continue
                elif all(s == "TRUE" for s in child_statuses):
                    if parent.get("requires_all_white_replies") and not parent["last_info"].get("all_white_expanded"):
                        added = self._expand_remaining_white_replies(pid)
                        if added > 0:
                            self.log_event({"event": "expand_remaining_white", "node": pid, "added": added})
                            break
                    plys = [self.state["nodes"][cid].get("proven_ply") for cid in parent["children"]]
                    excs = [self.state["nodes"][cid].get("exc_count") for cid in parent["children"]]
                    unblocked_exc = parent["last_info"].get("unblocked_exc", 0)
                    unblocked_ply = parent["last_info"].get("unblocked_ply")
                    parent["status"] = "TRUE"
                    if all(p is not None for p in plys):
                        parent["proven_ply"] = max(plys + ([unblocked_ply] if unblocked_ply is not None else []))
                    if all(e is not None for e in excs):
                        parent["exc_count"] = sum(excs) + unblocked_exc
                    parent["updated_at"] = now_str()
                    self.log_event({"event": "propagate_TRUE", "node": pid, "exc_sum": parent["exc_count"]})
                    cur_id = pid
                    continue
            break

    def _expand_remaining_white_replies(self, node_id: str) -> int:
        node = self.state["nodes"][node_id]
        node["last_info"]["all_white_expanded"] = True
        b, w = node["b"], node["w"]
        known = set(coord_to_idx(c) for c in node.get("known_true_replies", []))
        existing_w_moves = set()
        for cid in node["children"]:
            cw = self.state["nodes"][cid]["w"]
            if len(cw) == len(w) + 1:
                existing_w_moves.add(cw[-1])
        occ = set(b) | set(w)
        cands = [i for i in range(225) if i not in occ]
        added = 0
        own_w, opp_b = set(w), set(b)
        recent = b[-2:] + w[-2:]
        cands.sort(key=lambda m: -score_move(m, own_w, opp_b, recent))
        for rank, m in enumerate(cands):
            if m in known or m in existing_w_moves:
                continue
            cid = f"{node_id}__W_{idx_to_coord(m)}"
            ok = self.add_node(
                node_id=cid,
                name=f"{node['name']} + W:{idx_to_coord(m)}({m})",
                b=b,
                w=w + [m],
                turn=1,
                priority=node["priority"] + 0.01 * (rank + 1),
                parent_id=node_id,
                split_depth=node["split_depth"] + 1,
            )
            if ok:
                added += 1
        return added

    def _handle_root_true(self, root_id: str):
        node = self.state["nodes"][root_id]
        exc = node.get("exc_count")
        ply = node.get("proven_ply")
        if ply is not None and ply <= 31:
            exc = 0
            node["exc_count"] = 0
        msg = [
            f"=== CANDIDATE FOUND AT {now_str()} ===",
            f"Root ID: {root_id}",
            f"Name: {node['name']}",
            f"Black indices: {node['b']} ({','.join(idx_to_coord(x) for x in node['b'])})",
            f"White indices: {node['w']} ({','.join(idx_to_coord(x) for x in node['w'])})",
            f"Proven ply: {ply}",
            f"Exception count (extra_k=1): {exc}",
            f"Requires all white replies verified: {node.get('requires_all_white_replies')} (expanded={node['last_info'].get('all_white_expanded')})",
            f"Children: {len(node['children'])}",
            "",
        ]
        all_white_ok = (not node.get("requires_all_white_replies")) or bool(node["last_info"].get("all_white_expanded"))
        if exc is not None and exc < EXC_LIMIT and all_white_ok:
            with open(CANDIDATE_PATH, "a") as f:
                f.write("\n".join(msg) + "\n")
            self.log_event({"event": "CANDIDATE_FLAGGED", "root": root_id, "ply": ply, "exc": exc})

    def _remaining_budget(self, desired_sec: float) -> float:
        rem = STOP_EPOCH - time.time()
        return max(1.0, min(desired_sec, rem - 5.0))

    def _run_cmd(self, node_id: str, cmd: list[str], timeout_sec: float, log_path: str):
        timed_out = False
        eff_timeout = self._remaining_budget(timeout_sec)
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        with self.lock:
            self.active_procs[node_id] = proc
        try:
            out, _ = proc.communicate(timeout=eff_timeout)
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
            proc.kill()
            out, _ = proc.communicate()
            rc = -9
        finally:
            with self.lock:
                self.active_procs.pop(node_id, None)
        with open(log_path, "w") as f:
            f.write(f"# CMD: {' '.join(cmd)}\n# RC: {rc} TIMEOUT: {timed_out}\n")
            f.write(out or "")
        return rc, out or "", timed_out

    def _split_node(self, node_id: str, prefer_move=None):
        node = self.state["nodes"][node_id]
        b, w, turn = node["b"], node["w"], node["turn"]
        stones = len(b) + len(w)
        if stones >= MAX_SPLIT_STONES:
            node["status"] = "CAPPED"
            node["updated_at"] = now_str()
            self.log_event({"event": "split_capped", "node": node_id, "stones": stones})
            return

        occ = set(b) | set(w)
        all_empties = [i for i in range(225) if i not in occ]
        if turn == 2:
            cands = all_empties
        else:
            cands = near2_empty(b, w)
            node["last_info"]["incomplete_expansion"] = len(cands) < len(all_empties)

        own = set(b) if turn == 1 else set(w)
        opp = set(w) if turn == 1 else set(b)
        recent = b[-2:] + w[-2:]
        cands.sort(key=lambda m: -score_move(m, own, opp, recent))

        if prefer_move and prefer_move != "-":
            try:
                pm = coord_to_idx(prefer_move)
                if pm in cands:
                    cands.remove(pm)
                    cands.insert(0, pm)
            except Exception:
                pass

        known = set(coord_to_idx(c) for c in node.get("known_true_replies", [])) if turn == 2 else set()
        node["status"] = "SPLIT"
        if turn == 2:
            node["last_info"]["all_white_expanded"] = True
        node["updated_at"] = now_str()

        added = 0
        for rank, m in enumerate(cands):
            if m in known:
                continue
            tag = "B" if turn == 1 else "W"
            cid = f"{node_id}__{tag}_{idx_to_coord(m)}"
            nb = b + [m] if turn == 1 else b
            nw = w if turn == 1 else w + [m]
            ok = self.add_node(
                node_id=cid,
                name=f"{node['name']} + {tag}:{idx_to_coord(m)}({m})",
                b=nb,
                w=nw,
                turn=3 - turn,
                priority=node["priority"] + 0.05 * (rank + 1) + (0.5 if turn == 1 else 0.0),
                parent_id=node_id,
                split_depth=node["split_depth"] + 1,
            )
            if ok:
                added += 1
        self.log_event({"event": "split_node", "node": node_id, "turn": turn, "children_added": added})

    def solve_node(self, node_id: str):
        with self.lock:
            node = self.state["nodes"][node_id]
            b = list(node["b"])
            w = list(node["w"])
            turn = node["turn"]
            name = node["name"]
            node["attempts"] += 1
            attempt = node["attempts"]
            self.active_workers[node_id] = {"name": name, "started": time.time(), "solver": "init", "stones": len(b) + len(w), "turn": turn}

        stones = len(b) + len(w)
        rem_ply = TARGET_PLY - stones
        b_coords = ",".join(idx_to_coord(x) for x in b)
        w_coords = ",".join(idx_to_coord(x) for x in w)
        safe_id = re.sub(r"[^A-Za-z0-9_.-]", "_", node_id)[:120]

        result_status = None
        proven_ply = None
        exc_count = None
        info = {}
        prefer_move = None

        try:
            b_set, w_set = set(b), set(w)
            if has_five(b_set):
                result_status, proven_ply, exc_count = "TRUE", stones, (0 if stones <= 31 else 1)
                info = {"method": "terminal_5"}
            elif has_five(w_set):
                result_status = "FALSE"
                info = {"method": "white_5"}
            elif rem_ply <= 0:
                result_status = "FALSE"
                info = {"method": "rem_ply_0"}
            elif turn == 1:
                b_wins = winning_moves_in_one(set(b_set), set(w_set))
                if b_wins:
                    result_status = "TRUE"
                    proven_ply = stones + 1
                    exc_count = 0 if proven_ply <= 31 else 1
                    info = {"method": "black_win_in_1", "move": idx_to_coord(b_wins[0]), "moves": [idx_to_coord(x) for x in b_wins]}
            elif turn == 2:
                # Always check the side to move's immediate win before opponent threat shortcuts.
                w_wins = winning_moves_in_one(set(w_set), set(b_set))
                if w_wins:
                    result_status = "FALSE"
                    info = {"method": "white_win_in_1", "moves": [idx_to_coord(x) for x in w_wins]}
                elif rem_ply < 2:
                    result_status = "FALSE"
                    info = {"method": "rem_ply_lt_2"}
                else:
                    b_wins = winning_moves_in_one(set(b_set), set(w_set))
                    if len(b_wins) >= 2:
                        result_status = "TRUE"
                        proven_ply = stones + 2
                        exc_count = 0 if proven_ply <= 31 else (225 - stones)
                        info = {"method": "double_4", "threats": [idx_to_coord(x) for x in b_wins]}
                    elif len(b_wins) == 1:
                        m = b_wins[0]
                        other_replies = 225 - stones - 1
                        unblocked_exc = 0 if (stones + 2) <= 31 else other_replies
                        with self.lock:
                            node = self.state["nodes"][node_id]
                            node["status"] = "SPLIT"
                            node["last_info"]["forced_white_reply"] = idx_to_coord(m)
                            node["last_info"]["all_white_expanded"] = True
                            node["last_info"]["unblocked_exc"] = unblocked_exc
                            if unblocked_exc > 0:
                                node["last_info"]["unblocked_ply"] = stones + 2
                            node["updated_at"] = now_str()
                            cid = f"{node_id}__W_{idx_to_coord(m)}"
                            self.add_node(
                                node_id=cid,
                                name=f"{node['name']} + W:{idx_to_coord(m)}({m}) [forced]",
                                b=b,
                                w=w + [m],
                                turn=1,
                                priority=node["priority"] - 0.1,
                                parent_id=node_id,
                                split_depth=node["split_depth"] + 1,
                            )
                            self.save_state()
                        self.log_event({"event": "forced_white_split", "node": node_id, "reply": idx_to_coord(m)})
                        return

            if result_status is None:
                if turn == 1 and stones >= 20:
                    with self.lock:
                        self.active_workers[node_id]["solver"] = "min_exc_v2"
                    log_p = f"{LOGS_DIR}/{safe_id}_a{attempt}_minexc.log"
                    cmd = [
                        MIN_EXC_BIN, safe_id, "1", str(EXC_LIMIT), str(MIN_EXC_NODES),
                        ",".join(str(x) for x in b), ",".join(str(x) for x in w),
                    ]
                    rc, out, to = self._run_cmd(node_id, cmd, MIN_EXC_SEC, log_p)
                    m_some = re.search(r'Some\(\((\d+),\s*"([^"]+)"\)\).*ab=(true|false)', out)
                    m_none = re.search(r"=> None \(nodes=(\d+), ab=(true|false)", out)
                    if m_some:
                        result_status = "TRUE"
                        exc_count = int(m_some.group(1))
                        proven_ply = 31 if exc_count == 0 else 33
                        info = {"solver": "min_exc_v2", "first": m_some.group(2), "exc": exc_count, "ab": m_some.group(3)}
                    else:
                        # min_exc_v2 only searches near2 moves, so None (even with ab=false)
                        # is NOT a full-board refutation; fall through to full-board v298_t1.
                        with self.lock:
                            self.active_workers[node_id]["solver"] = "v298_t1"
                        log_p2 = f"{LOGS_DIR}/{safe_id}_a{attempt}_v298.log"
                        cmd2 = [
                            V298_BIN, "--bset", b_coords, "--wset", w_coords,
                            "--turn", "1", "--horizon", str(rem_ply),
                            "--maxnodes", str(V298_MAXNODES), "--tt-bits", str(TT_BITS),
                        ]
                        rc2, out2, to2 = self._run_cmd(node_id, cmd2, V298_SEC, log_p2)
                        ans = re.search(r"answer=(\w+)", out2)
                        fst = re.search(r"first=(\S+)", out2)
                        prefer_move = fst.group(1) if fst else None
                        if ans and ans.group(1) == "TRUE":
                            result_status, proven_ply = "TRUE", 33
                            info = {"solver": "v298_t1", "first": prefer_move}
                        elif ans and ans.group(1) == "FALSE":
                            result_status = "FALSE"
                            info = {"solver": "v298_t1"}
                        else:
                            result_status = "SPLIT"
                            info = {"solver": "v298_t1", "timeout": to2, "ans": ans.group(1) if ans else "NONE"}

                elif turn == 1 and stones <= 18:
                    with self.lock:
                        self.active_workers[node_id]["solver"] = "v295"
                    log_p = f"{LOGS_DIR}/{safe_id}_a{attempt}_v295.log"
                    eff_sec = int(self._remaining_budget(V295_SEC))
                    cmd = [
                        V295_BIN, "--attacker", "1", "--bset", b_coords, "--wset", w_coords,
                        "--turn", "1", "--rem-ply", str(rem_ply),
                        "--tt-bits", str(TT_BITS), "--max-sec", str(eff_sec),
                    ]
                    rc, out, to = self._run_cmd(node_id, cmd, eff_sec + 30, log_p)
                    st_m = re.search(r"STATUS=(\w+)", out)
                    pn_m = re.search(r"pn=(\d+)", out)
                    dn_m = re.search(r"dn=(\d+)", out)
                    tp_m = re.search(r"total_ply=(-?\d+)", out)
                    fs_m = re.search(r"first=(\S+)", out)
                    sc_m = re.search(r"seconds=([\d.]+)", out)
                    st = st_m.group(1) if st_m else "ERR"
                    prefer_move = fs_m.group(1) if fs_m else None
                    info = {
                        "solver": "v295", "status": st,
                        "pn": int(pn_m.group(1)) if pn_m else None,
                        "dn": int(dn_m.group(1)) if dn_m else None,
                        "first": prefer_move,
                        "seconds": float(sc_m.group(1)) if sc_m else None,
                    }
                    if st == "PROVED":
                        result_status = "TRUE"
                        proven_ply = int(tp_m.group(1)) if tp_m and int(tp_m.group(1)) > 0 else 33
                        if proven_ply <= 31:
                            exc_count = 0
                    else:
                        # v295 uses restricted threat/Top-K move generation at OR nodes, so
                        # DISPROVED/BOUNDED_FAIL (dn=0) is NOT a full-board refutation; fall through.
                        if stones >= 16 and not self.stop_event.is_set() and time.time() < STOP_EPOCH - 60:
                            with self.lock:
                                self.active_workers[node_id]["solver"] = "v298_t1"
                            log_p2 = f"{LOGS_DIR}/{safe_id}_a{attempt}_v298.log"
                            cmd2 = [
                                V298_BIN, "--bset", b_coords, "--wset", w_coords,
                                "--turn", "1", "--horizon", str(rem_ply),
                                "--maxnodes", str(V298_MAXNODES), "--tt-bits", str(TT_BITS),
                            ]
                            rc2, out2, to2 = self._run_cmd(node_id, cmd2, V298_SEC, log_p2)
                            ans = re.search(r"answer=(\w+)", out2)
                            fst2 = re.search(r"first=(\S+)", out2)
                            if fst2 and fst2.group(1) != "-":
                                prefer_move = fst2.group(1)
                            if ans and ans.group(1) == "TRUE":
                                result_status, proven_ply = "TRUE", 33
                                info["v298"] = "TRUE"
                            elif ans and ans.group(1) == "FALSE":
                                result_status = "FALSE"
                                info["v298"] = "FALSE"
                            else:
                                result_status = "SPLIT"
                                info["v298"] = ans.group(1) if ans else "TIMEOUT"
                        else:
                            result_status = "SPLIT"

                else:
                    t_budget = 600 if stones >= 15 else 180
                    with self.lock:
                        self.active_workers[node_id]["solver"] = "v298_t2"
                    log_p = f"{LOGS_DIR}/{safe_id}_a{attempt}_v298_t2.log"
                    cmd = [
                        V298_BIN, "--bset", b_coords, "--wset", w_coords,
                        "--turn", "2", "--horizon", str(rem_ply),
                        "--maxnodes", str(V298_MAXNODES), "--tt-bits", str(TT_BITS),
                    ]
                    rc, out, to = self._run_cmd(node_id, cmd, t_budget, log_p)
                    ans = re.search(r"answer=(\w+)", out)
                    fst = re.search(r"first=(\S+)", out)
                    sc_m = re.search(r"seconds=([\d.]+)", out)
                    prefer_move = fst.group(1) if fst else None
                    info = {
                        "solver": "v298_t2",
                        "ans": ans.group(1) if ans else "TIMEOUT",
                        "first": prefer_move,
                        "seconds": float(sc_m.group(1)) if sc_m else None,
                    }
                    if ans and ans.group(1) == "TRUE":
                        result_status, proven_ply = "TRUE", 33
                        if rem_ply >= 3 and not self.stop_event.is_set() and time.time() < STOP_EPOCH - 30:
                            log_p31 = f"{LOGS_DIR}/{safe_id}_a{attempt}_v298_t2_p31.log"
                            cmd31 = [
                                V298_BIN, "--bset", b_coords, "--wset", w_coords,
                                "--turn", "2", "--horizon", str(rem_ply - 2),
                                "--maxnodes", str(10_000_000), "--tt-bits", str(TT_BITS),
                            ]
                            _, out31, _ = self._run_cmd(node_id, cmd31, 120, log_p31)
                            ans31 = re.search(r"answer=(\w+)", out31)
                            if ans31 and ans31.group(1) == "TRUE":
                                proven_ply = 31
                                exc_count = 0
                                info["p31"] = "TRUE"
                    elif ans and ans.group(1) == "FALSE":
                        result_status = "FALSE"
                    else:
                        result_status = "SPLIT"

            with self.lock:
                node = self.state["nodes"][node_id]
                if node["status"] == "PRUNED":
                    return
                if self.stop_event.is_set() or time.time() >= STOP_EPOCH:
                    if result_status not in ("TRUE", "FALSE"):
                        node["status"] = "PENDING"
                        self.save_state()
                        return
                node["last_solver"] = info.get("solver", info.get("method"))
                node["last_info"].update(info)
                node["updated_at"] = now_str()

                if result_status in ("TRUE", "FALSE"):
                    node["status"] = result_status
                    if proven_ply is not None:
                        node["proven_ply"] = proven_ply
                    if exc_count is not None:
                        node["exc_count"] = exc_count
                    self.completed_since_start += 1
                    self.log_event({
                        "event": f"node_{result_status}", "node": node_id,
                        "stones": stones, "turn": turn, "ply": proven_ply, "exc": exc_count, "info": info,
                    })
                    self.propagate_up(node_id)
                elif result_status == "SPLIT":
                    self._split_node(node_id, prefer_move=prefer_move)
                else:
                    node["status"] = "PENDING"
                self.save_state()
                self.write_status()
        except Exception as e:
            with self.lock:
                node = self.state["nodes"][node_id]
                if node["status"] == "RUNNING":
                    node["status"] = "PENDING"
                node["last_info"]["error"] = str(e)
                self.save_state()
            self.log_event({"event": "worker_error", "node": node_id, "error": str(e)})
        finally:
            with self.lock:
                self.active_workers.pop(node_id, None)

    def pick_next_pending(self):
        with self.lock:
            cands = [n for n in self.state["nodes"].values() if n["status"] == "PENDING"]
            if not cands:
                return None
            cands.sort(key=lambda n: (n["priority"], -len(n["b"]) - len(n["w"]), n["id"]))
            # Share workers across starting positions so pos12_J8 cannot starve the rest.
            nodes = self.state["nodes"]
            def root_of(n):
                while n.get("parent_id") and n["parent_id"] in nodes:
                    n = nodes[n["parent_id"]]
                return n["id"]
            def group_of(r):
                if r in ("pos12_J8", "alt10_H10"):
                    return r
                if r.startswith("a10_leaf14"):
                    return "a10_leaf14"
                if r.startswith("alt10_"):
                    return "alt10_other"
                if r.startswith("after10_"):
                    return "after10"
                if r.startswith("alt08_"):
                    return "alt08"
                if r.startswith("after08_"):
                    return "after08"
                return r
            running = [n for n in nodes.values() if n["status"] == "RUNNING"]
            active = {}
            active_roots = set()
            for n in running:
                r = root_of(n)
                active_roots.add(r)
                g = group_of(r)
                active[g] = active.get(g, 0) + 1
            quotas = {"pos12_J8": 3, "alt10_H10": 2}
            others_active = sum(v for g, v in active.items() if g not in quotas)

            info = []
            for i, n in enumerate(cands):
                r = root_of(n)
                info.append((i, n, r, group_of(r)))
            chosen = None
            # Prefer a group whose current fill is lowest.
            for g, q in sorted(quotas.items(), key=lambda kv: active.get(kv[0], 0) / kv[1]):
                if active.get(g, 0) < q:
                    match = next((n for _, n, _, gg in info if gg == g), None)
                    if match is not None:
                        # Alternate initial picks; fill the group with the smallest fraction.
                        if chosen is None or active.get(g, 0) / q < chosen_frac:
                            chosen = match
                            chosen_frac = active.get(g, 0) / q
            others = [x for x in info if x[3] not in quotas]
            if others and (others_active < 2 or chosen is None):
                stats = {}
                for n in nodes.values():
                    if n.get("attempts", 0):
                        g = group_of(root_of(n))
                        stats[g] = stats.get(g, 0) + n.get("attempts", 0)
                if not hasattr(self, "_fair_counts"):
                    self._fair_counts = {}
                def key(x):
                    i, n, r, g = x
                    # Keep at most one worker per other root while alternatives exist.
                    return (
                        active.get(g, 0),
                        self._fair_counts.get(g, 0),
                        r in active_roots,
                        i,
                    )
                x = min(others, key=key)
                if others_active < 2 or chosen is None:
                    chosen = x[1]
                    self._fair_counts[x[3]] = self._fair_counts.get(x[3], 0) + 1
            if chosen is None:
                chosen = cands[0]
            chosen["status"] = "RUNNING"
            chosen["updated_at"] = now_str()
            self.save_state()
            return chosen["id"]

    def write_status(self):
        counts = {}
        for n in self.state["nodes"].values():
            counts[n["status"]] = counts.get(n["status"], 0) + 1
        rem_sec = max(0, int(STOP_EPOCH - time.time()))
        rem_h, rem_m = divmod(rem_sec // 60, 60)
        up_m = int((time.time() - self.start_time) // 60)
        bt = chr(96)

        mem_line = ""
        try:
            mi = {}
            with open("/proc/meminfo") as f:
                for line in f:
                    k, v = line.split(":", 1)
                    mi[k.strip()] = int(v.strip().split()[0])
            avail_gb = mi.get("MemAvailable", 0) / (1024 * 1024)
            tot_gb = mi.get("MemTotal", 0) / (1024 * 1024)
            mem_line = f"{tot_gb - avail_gb:.2f} / {tot_gb:.2f} GiB used ({avail_gb:.2f} GiB avail)"
        except Exception:
            mem_line = "n/a"

        lines = [
            "# Gomoku15-31 Ply-33 Campaign Status",
            "",
            f"- **Updated**: {now_str()}",
            f"- **Driver PID**: {bt}{os.getpid()}{bt} | **Uptime**: {up_m} min | **Time until 2027-01-01 00:00 UTC+8**: {rem_h}h {rem_m}m",
            f"- **Workers**: {len(self.active_workers)} / {MAX_WORKERS} active | **RAM**: {mem_line}",
            f"- **Nodes**: total={len(self.state['nodes'])} | " + " | ".join(f"{k}={v}" for k, v in sorted(counts.items())),
            f"- **CANDIDATE file**: {'PRESENT! CHECK IMMEDIATELY!' if os.path.exists(CANDIDATE_PATH) else 'none yet'}",
            "",
            "## Active Workers",
        ]
        if self.active_workers:
            for nid, w in list(self.active_workers.items()):
                el = int(time.time() - w["started"])
                lines.append(f"- {bt}{nid}{bt} ({w['stones']} stones, turn={w['turn']}, solver={bt}{w['solver']}{bt}, {el}s)")
        else:
            lines.append("- (idle)")

        lines += [
            "",
            "## Top-Level Campaign Roots (Priority Order)",
            "| Prio | Root ID | Stones | Status | Ply | Exc | Children (T/F/P/S/R) | Notes |",
            "|---:|---|---:|---|---:|---:|---|---|",
        ]
        roots = [self.state["nodes"][rid] for rid in self.state["roots"] if rid in self.state["nodes"]]
        roots.sort(key=lambda r: (r["priority"], r["id"]))
        for r in roots:
            cc = {"TRUE": 0, "FALSE": 0, "PENDING": 0, "SPLIT": 0, "RUNNING": 0}
            for cid in r["children"]:
                cs = self.state["nodes"][cid]["status"]
                if cs in cc:
                    cc[cs] += 1
            c_str = f"{cc['TRUE']}/{cc['FALSE']}/{cc['PENDING']}/{cc['SPLIT']}/{cc['RUNNING']}" if r["children"] else "-"
            note = r["last_info"].get("solver") or r["last_info"].get("status") or r["last_info"].get("note") or ""
            if r["last_info"].get("pn") is not None:
                note += f" pn={r['last_info']['pn']} dn={r['last_info'].get('dn')}"
            lines.append(
                f"| {r['priority']:.0f} | {bt}{r['id']}{bt} | {len(r['b'])+len(r['w'])} | **{r['status']}** | "
                f"{r['proven_ply'] or '-'} | {r['exc_count'] if r['exc_count'] is not None else '-'} | {c_str} | {note} |"
            )

        tmp = STATUS_PATH + ".tmp"
        with open(tmp, "w") as f:
            f.write("\n".join(lines) + "\n")
        os.replace(tmp, STATUS_PATH)

    def kill_all_children(self):
        with self.lock:
            procs = list(self.active_procs.values())
        for p in procs:
            try:
                p.kill()
            except Exception:
                pass

    def run(self):
        os.makedirs(LOGS_DIR, exist_ok=True)
        lock_fd = open(LOCK_PATH, "w")
        try:
            fcntl.flock(lock_fd.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("Another campaign driver instance is already running (driver.lock held).", file=sys.stderr)
            sys.exit(1)
        lock_fd.write(f"pid={os.getpid()} started={now_str()}\n")
        lock_fd.flush()
        with open(PID_PATH, "w") as f:
            f.write(str(os.getpid()) + "\n")

        def handle_sig(signum, frame):
            self.stop_event.set()
            self.kill_all_children()

        signal.signal(signal.SIGTERM, handle_sig)
        signal.signal(signal.SIGINT, handle_sig)

        self.log_event({"event": "driver_start", "pid": os.getpid(), "workers": MAX_WORKERS})
        self.write_status()

        last_status_t = time.time()
        futures = set()
        with ThreadPoolExecutor(max_workers=MAX_WORKERS) as pool:
            try:
                while not self.stop_event.is_set():
                    if time.time() >= STOP_EPOCH:
                        self.log_event({"event": "deadline_reached"})
                        self.stop_event.set()
                        self.kill_all_children()
                        break
                    if os.path.exists(STOP_PATH):
                        self.log_event({"event": "stop_file_detected"})
                        self.stop_event.set()
                        self.kill_all_children()
                        break

                    with self.lock:
                        self.ingest_add_queue()

                    done = {f for f in futures if f.done()}
                    futures -= done

                    while len(futures) < MAX_WORKERS and not self.stop_event.is_set():
                        nid = self.pick_next_pending()
                        if nid is None:
                            break
                        futures.add(pool.submit(self.solve_node, nid))

                    if time.time() - last_status_t >= 30:
                        with self.lock:
                            self.write_status()
                        last_status_t = time.time()

                    if not futures:
                        time.sleep(5)
                    else:
                        time.sleep(1)
            finally:
                self.kill_all_children()
                for f in futures:
                    try:
                        f.result(timeout=5)
                    except Exception:
                        pass
                with self.lock:
                    for n in self.state["nodes"].values():
                        if n["status"] == "RUNNING":
                            n["status"] = "PENDING"
                    self.save_state()
                    self.write_status()
                self.log_event({"event": "driver_stop", "pid": os.getpid()})
                lock_fd.close()


def seed_campaign():
    drv = CampaignDriver()
    b06 = [112, 126, 141]
    w06 = [128, 98, 143]
    b08 = b06 + [158]
    w08 = w06 + [97]
    b10 = b08 + [113]
    w10 = w08 + [95]
    bAlt08 = b06 + [113]
    wAlt08 = w06 + [111]
    bAlt10 = bAlt08 + [127]
    wAlt10 = wAlt08 + [155]
    bPos12 = bAlt10 + [97]
    wPos12 = wAlt10 + [82]

    # 1. Priority 10: pos12 + B:J8(114) (59/61 White replies already ply-31 TRUE; W:J7 & W:J9 open)
    if drv.add_node(
        "pos12_J8", "pos12 + B:J8(114) [59/61 W replies ply-31 TRUE; W:J7 & W:J9 open]",
        bPos12 + [114], wPos12, turn=2, priority=10, requires_all_white_replies=True,
    ):
        drv.state["nodes"]["pos12_J8"]["status"] = "SPLIT"
        drv.state["nodes"]["pos12_J8"]["last_info"]["all_white_expanded"] = True
        drv.state["nodes"]["pos12_J8"]["last_info"]["note"] = "59/61 replies ply-31 TRUE in R4; J7 & J9 open"
        drv.add_node("pos12_J8__W_J7", "pos12 + B:J8(114) + W:J7(99)", bPos12 + [114], wPos12 + [99], turn=1, priority=10.1, parent_id="pos12_J8", split_depth=1)
        drv.add_node("pos12_J8__W_J9", "pos12 + B:J8(114) + W:J9(129)", bPos12 + [114], wPos12 + [129], turn=1, priority=10.2, parent_id="pos12_J8", split_depth=1)

    # 2. Priority 20: alt10 + B:H10(142) (3/4 blocking replies H7/H12/H6 already ply-31 TRUE; W:H11 open)
    if drv.add_node(
        "alt10_H10", "alt10 + B:H10(142) [W:H7/H12/H6 ply-31 TRUE; W:H11 open]",
        bAlt10 + [142], wAlt10, turn=2, priority=20,
        known_true_replies=["H7", "H12", "H6"], requires_all_white_replies=True,
    ):
        drv.state["nodes"]["alt10_H10"]["status"] = "SPLIT"
        drv.add_node("alt10_H10__W_H11", "alt10 + B:H10(142) + W:H11(157)", bAlt10 + [142], wAlt10 + [157], turn=1, priority=20.1, parent_id="alt10_H10", split_depth=1)

    # 3. Priority 30: Other ply-11 Black moves after alt10
    for i, mv in enumerate(["H11", "J8", "F9", "I11", "J7", "G11", "F10", "J9", "E9", "H6"]):
        m = coord_to_idx(mv)
        drv.add_node(f"alt10_{mv}", f"alt10 + B:{mv}({m})", bAlt10 + [m], wAlt10, turn=2, priority=30 + i * 0.5, requires_all_white_replies=True)

    # 4. Priority 39-40: a10_leaf14
    bA10Leaf14 = b10 + [96, 127]
    wA10Leaf14 = w10 + [111, 155]
    drv.add_node("a10_leaf14_F9", "a10_leaf14 + B:F9(125) [R4 pn=80 survivor]", bA10Leaf14 + [125], wA10Leaf14, turn=2, priority=39, requires_all_white_replies=True)
    drv.add_node("a10_leaf14", "a10_leaf14 (after10 + G7/G8 + H9/F11)", bA10Leaf14, wA10Leaf14, turn=1, priority=40)

    # 5. Priority 50: Other after10 deviations
    for i, mv in enumerate(["H9", "G8", "G11", "H10", "F11", "J8", "F9", "H11", "E8", "F10"]):
        m = coord_to_idx(mv)
        drv.add_node(f"after10_{mv}", f"after10 + B:{mv}({m})", b10 + [m], w10, turn=2, priority=50 + i * 0.5, requires_all_white_replies=True)

    # 6. Priority 60: Other alternative08 deviations
    for i, mv in enumerate(["H7", "H10", "J7", "I11", "F9", "G11", "J8", "H11", "F11"]):
        m = coord_to_idx(mv)
        drv.add_node(f"alt08_{mv}", f"alternative08 + B:{mv}({m})", bAlt08 + [m], wAlt08, turn=2, priority=60 + i * 0.5, requires_all_white_replies=True)

    # 7. Priority 70: Other after08 deviations
    for i, mv in enumerate(["H9", "G8", "H10", "F9", "J7", "G11", "H11", "F10"]):
        m = coord_to_idx(mv)
        drv.add_node(f"after08_{mv}", f"after08 + B:{mv}({m})", b08 + [m], w08, turn=2, priority=70 + i * 0.5, requires_all_white_replies=True)

    drv.save_state()
    drv.write_status()
    print(f"Seeded campaign: {len(drv.state['roots'])} roots, {len(drv.state['nodes'])} total nodes.")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("seed")
    sub.add_parser("run")
    sub.add_parser("status")
    p_add = sub.add_parser("add")
    p_add.add_argument("--id", required=True)
    p_add.add_argument("--name", default="")
    p_add.add_argument("--b", required=True)
    p_add.add_argument("--w", required=True)
    p_add.add_argument("--turn", type=int, choices=[1, 2], required=True)
    p_add.add_argument("--priority", type=float, default=25.0)
    p_add.add_argument("--require-all-white", action="store_true")

    args = ap.parse_args()
    if args.cmd == "seed":
        seed_campaign()
    elif args.cmd == "run":
        drv = CampaignDriver()
        drv.run()
    elif args.cmd == "status":
        if os.path.exists(STATUS_PATH):
            with open(STATUS_PATH) as f:
                print(f.read())
        else:
            print("No STATUS.md yet.")
    elif args.cmd == "add":
        item = {
            "id": args.id,
            "name": args.name or args.id,
            "b": args.b,
            "w": args.w,
            "turn": args.turn,
            "priority": args.priority,
            "requires_all_white_replies": args.require_all_white,
        }
        with open(ADD_QUEUE_PATH, "a") as f:
            f.write(json.dumps(item) + "\n")
        print(f"Queued {args.id} in {ADD_QUEUE_PATH} (will be picked up automatically by running driver).")


if __name__ == "__main__":
    main()
