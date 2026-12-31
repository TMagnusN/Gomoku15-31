#!/usr/bin/env python3
import json, subprocess
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def idx_to_coord(i):
    return chr(65 + (i % 15)) + str((i // 15) + 1)

def coord_to_idx(s):
    return (int(s[1:]) - 1) * 15 + (ord(s[0]) - 65)

def run_v298(b_list, w_list, turn, horizon, maxnodes=30_000_000, timeout=30):
    b_str = ",".join(idx_to_coord(i) for i in b_list)
    w_str = ",".join(idx_to_coord(i) for i in w_list)
    cmd = [V298, "--bset", b_str, "--wset", w_str, "--turn", str(turn), "--horizon", str(horizon), "--tt-bits", "18", "--maxnodes", str(maxnodes)]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    out = p.stdout.strip()
    if "answer=TRUE" in out: return "TRUE"
    if "answer=FALSE" in out: return "FALSE"
    return "UNK:" + out

def exact_cost(B, W, H, limit):
    # Returns (cost, best_move) if cost < limit, else None
    if limit <= 0:
        return None
    if run_v298(B, W, 1, H) == "TRUE":
        return (0, None)
    if limit == 1:
        return None
    if H == 1:
        # Must win in 3 plies (ply 33)
        if run_v298(B, W, 1, 3) == "TRUE":
            return (1, "LAST")
        return None
    occ = set(B) | set(W)
    empties = [i for i in range(225) if i not in occ]
    # PASS gate
    pass_ok = []
    with ThreadPoolExecutor(max_workers=7) as ex:
        futs = [(x, ex.submit(run_v298, B + [x], W, 1, H - 2)) for x in empties]
        for x, f in futs:
            if f.result() == "TRUE":
                pass_ok.append(x)
    best = None
    for x in pass_ok:
        if run_v298(B + [x], W, 2, H + 1) != "TRUE":
            continue
        rem = [y for y in empties if y != x]
        fail_ys = []
        with ThreadPoolExecutor(max_workers=7) as ex:
            futs = [(y, ex.submit(run_v298, B + [x], W + [y], 1, H - 2)) for y in rem]
            for y, f in futs:
                if f.result() != "TRUE":
                    fail_ys.append(y)
        if len(fail_ys) >= limit:
            continue
        total = 0
        ok = True
        for y in fail_ys:
            sub = exact_cost(B + [x], W + [y], H - 2, limit - total)
            if sub is None:
                ok = False
                break
            total += sub[0]
            if total >= limit:
                ok = False
                break
        if ok and total < limit:
            limit = total
            best = (total, idx_to_coord(x))
            if limit == 0:
                return best
    return best

with open(f"{ROOT}/solver/repair/exceptions.json") as f:
    bps = {bp["pathKey"]: bp for bp in json.load(f)}

tests = [
    ("ply25_F11_I12_J9", "E8", ["D7"], 3),
    ("ply25_F11_I12_J11", "E8", ["D7"], 6),
    ("ply25_F11_I12_K9", "E8", ["D7"], 6),
    ("ply21_J11", "F10", ["E11", "K12"], 3),
    ("ply21_J11", "E11", ["F11"], 3),
]

for key, b_coord, fail_ws, curr_exc in tests:
    bp = bps[key]
    B = bp["blackMoves"] + [coord_to_idx(b_coord)]
    W = bp["whiteMoves"]
    H = bp["horizon31"]
    total = 0
    details = []
    ok = True
    for wc in fail_ws:
        sub = exact_cost(B, W + [coord_to_idx(wc)], H - 2, curr_exc - total)
        if sub is None:
            details.append(f"W:{wc}>={curr_exc - total}")
            ok = False
            break
        total += sub[0]
        details.append(f"W:{wc}={sub[0]}(B:{sub[1]})")
    print(f"{key} + B:{b_coord} (curr_exc={curr_exc}) => ok={ok} total={total if ok else f'>={curr_exc}'} {details}")
