#!/usr/bin/env python3
import subprocess, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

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


def run_v298(B, W, t, h, maxnodes=25000000, timeout=25):
    try:
        p = subprocess.run([V298,"--bset",",".join(map(c,B)),"--wset",",".join(map(c,W)),"--turn",str(t),"--horizon",str(h),"--tt-bits","18","--maxnodes",str(maxnodes)], capture_output=True, text=True, timeout=timeout)
        if "answer=TRUE" in p.stdout: return "TRUE"
        if "answer=FALSE" in p.stdout: return "FALSE"
        return "UNK"
    except subprocess.TimeoutExpired:
        return "TIMEOUT"

memo = {}

def _memo_update(key, lb=None, ub=None, move=None):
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

def exact_bounds(B, W, H, limit, depth=0):
    """Exact full-board cost DP returning proven interval bounds (lb, ub, move)."""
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
        _memo_update(key, lb=limit)
        return (max(c_lb, limit), c_ub, c_move)
    if has_five(B):
        _memo_update(key, lb=0, ub=0, move=None)
        return (0, 0, None)
    if c_lb >= limit:
        return (c_lb, c_ub, c_move)
    if c_ub is not None and c_lb == c_ub:
        return (c_lb, c_ub, c_move)

    lb = c_lb
    ub = c_ub
    best_move = c_move

    ans = run_v298(B, W, 1, H)
    if ans == "TRUE":
        _memo_update(key, lb=0, ub=0, move=None)
        return (0, 0, None)
    if ans == "FALSE":
        lb = max(lb, 1)
        _memo_update(key, lb=lb)
        if lb >= limit:
            return (lb, ub, best_move)
    if limit == 1:
        return (lb, ub, best_move)
    if H == 1:
        a3 = run_v298(B, W, 1, 3)
        if a3 == "TRUE":
            if ub is None or 1 < ub:
                ub = 1
                best_move = "LAST"
            _memo_update(key, lb=lb, ub=ub, move=best_move)
            return (lb, ub, best_move)
        if a3 == "FALSE":
            lb = max(lb, limit)
            _memo_update(key, lb=lb)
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
            _memo_update(key, lb=0, ub=0, move=c(x))
            return (0, 0, c(x))
    with ThreadPoolExecutor(max_workers=7) as ex:
        pass_res = list(ex.map(lambda x: run_v298(B+[x], W, 1, H-2), empties))
    pass_ok = [x for x, r in zip(empties, pass_res) if not (r == "FALSE" and search_limit <= len(empties) - 1)]
    with ThreadPoolExecutor(max_workers=7) as ex:
        p33_res = list(ex.map(lambda x: run_v298(B+[x], W, 2, H+1), pass_ok))
    p33_ok = []
    for x, r in zip(pass_ok, p33_res):
        if r == "TRUE":
            p33_ok.append(x)
        elif r != "FALSE":
            had_unknown = True
    if depth == 0:
        print(f"  depth=0 H={H} pass_ok={len(pass_ok)} p33_ok={[c(x) for x in p33_ok]} had_unknown={had_unknown}", flush=True)

    for x in p33_ok:
        cur_limit = search_limit
        if cur_limit <= lb:
            break
        rem = [y for y in empties if y != x]
        with ThreadPoolExecutor(max_workers=7) as ex:
            y_res = list(ex.map(lambda y: run_v298(B+[x], W+[y], 1, H-2), rem))
        refuted_ys = [y for y, r in zip(rem, y_res) if r == "FALSE"]
        unknown_ys = [y for y, r in zip(rem, y_res) if r not in ("TRUE", "FALSE")]
        if depth <= 1:
            print(f"    {'  '*depth}B:{c(x)} -> refuted_ys({len(refuted_ys)})={[c(y) for y in refuted_ys[:15]]} unknown_ys({len(unknown_ys)})", flush=True)
        if len(refuted_ys) >= cur_limit:
            continue
        if unknown_ys:
            had_unknown = True
            continue
        total_lb = 0
        total_ub = 0
        move_had_unknown = False
        move_refuted = False
        n_ref = len(refuted_ys)
        for idx, y in enumerate(refuted_ys):
            rem_after = n_ref - 1 - idx
            sub_limit = cur_limit - total_lb - rem_after
            if sub_limit <= 0:
                move_refuted = True
                break
            sub_lb, sub_ub, _ = exact_bounds(B+[x], W+[y], H-2, sub_limit, depth+1)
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
            _memo_update(key, lb=lb, ub=ub, move=best_move)
            if depth == 0:
                print(f"  >>> NEW BEST at depth=0: cost={total_ub} (lb={total_lb}) via B:{c(x)}", flush=True)
            if total_ub == 0:
                _memo_update(key, lb=0, ub=0, move=best_move)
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
    _memo_update(key, lb=lb, ub=ub, move=best_move)
    return (lb, ub, best_move)

def exact_cost(B, W, H, limit, depth=0):
    """Exact full-board cost DP returning:
      ("SOLVED", cost, move) | ("UPPER_BOUND", (lb, ub), move) | ("LOWER_BOUND", None, None) | ("UNKNOWN", None, None).
    """
    lb, ub, move = exact_bounds(B, W, H, limit, depth)
    if lb >= limit:
        return ("LOWER_BOUND", None, None)
    if ub is not None and ub < limit:
        if lb == ub:
            return ("SOLVED", ub, move)
        return ("UPPER_BOUND", (lb, ub), move)
    return ("UNKNOWN", None, None)


if __name__ == "__main__":
    B0 = [112,126,141,158,113,99,111,94,140]
    W0 = [128,98,143,97,95,127,96,110,156]

    print("=== Testing a16_F10_WG11 + B:J8(114) + W:K8(115) (H=11, lim=30) ===", flush=True)
    t0 = time.time()
    r1 = exact_cost(B0 + [114], W0 + [115], 11, 30)
    print(f"RESULT B:J8/W:K8 => {r1} ({time.time()-t0:.1f}s)", flush=True)

    print("=== Testing a16_F10_WG11 + B:D10(138) + W:E10(139) (H=11, lim=30) ===", flush=True)
    t0 = time.time()
    r2a = exact_cost(B0 + [138], W0 + [139], 11, 30)
    print(f"RESULT B:D10/W:E10 => {r2a} ({time.time()-t0:.1f}s)", flush=True)
    if r2a[0] == "SOLVED" and r2a[1] < 30:
        print(f"=== Testing a16_F10_WG11 + B:D10(138) + W:H10(142) (H=11, lim={30-r2a[1]}) ===", flush=True)
        t0 = time.time()
        r2b = exact_cost(B0 + [138], W0 + [142], 11, 30 - r2a[1])
        print(f"RESULT B:D10/W:H10 => {r2b} ({time.time()-t0:.1f}s)", flush=True)
    elif r2a[0] == "UPPER_BOUND":
        lb_a, ub_a = r2a[1]
        print(f"=== Testing a16_F10_WG11 + B:D10(138) + W:H10(142) (H=11, lim={30-lb_a}, from lb={lb_a}, ub={ub_a}) ===", flush=True)
        t0 = time.time()
        r2b = exact_cost(B0 + [138], W0 + [142], 11, 30 - lb_a)
        print(f"RESULT B:D10/W:H10 => {r2b} ({time.time()-t0:.1f}s)", flush=True)
