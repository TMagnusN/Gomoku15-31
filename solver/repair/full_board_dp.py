#!/usr/bin/env python3
import json, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def idx_to_coord(i):
    return chr(65 + (i % 15)) + str((i // 15) + 1)

def run_v298(b_list, w_list, turn, horizon, maxnodes=30_000_000, timeout=30):
    b_str = ",".join(idx_to_coord(i) for i in b_list)
    w_str = ",".join(idx_to_coord(i) for i in w_list)
    cmd = [V298, "--bset", b_str, "--wset", w_str, "--turn", str(turn), "--horizon", str(horizon), "--tt-bits", "18", "--maxnodes", str(maxnodes)]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out = p.stdout.strip()
        if "answer=TRUE" in out:
            return "TRUE", out
        if "answer=FALSE" in out:
            return "FALSE", out
        return "UNKNOWN", out
    except subprocess.TimeoutExpired:
        return "TIMEOUT", f"TIMEOUT({timeout}s)"

with open(f"{ROOT}/solver/repair/exceptions.json") as f:
    bps = json.load(f)

# Multi-exception nodes in ending (ply 25 down to 19)
targets = [bp for bp in bps if bp["excCount"] >= 2]
targets.sort(key=lambda x: (-x["ply"], x["excCount"]))

def analyze_node(bp):
    t0 = time.time()
    B = bp["blackMoves"]
    W = bp["whiteMoves"]
    H = bp["horizon31"]
    exc = bp["excCount"]
    occ = set(B) | set(W)
    empties = [i for i in range(225) if i not in occ]

    # Step 1: PASS-gate on ALL 225 empty squares: v298(B+{x}, W, turn=1, horizon=H-2)
    pass_ok = []
    pass_unk = []
    def check_pass(x):
        ans, out = run_v298(B + [x], W, 1, H - 2, maxnodes=20_000_000, timeout=20)
        return x, ans, out

    with ThreadPoolExecutor(max_workers=7) as ex:
        for x, ans, out in ex.map(check_pass, empties):
            if ans == "TRUE":
                pass_ok.append(x)
            elif ans != "FALSE":
                pass_unk.append((x, ans))

    # Step 2: For pass_ok moves, check ply-33 legality: v298(B+{x}, W, turn=2, horizon=H+1)
    # AND count how many White replies fail ply-31 (lower bound on cost)
    surviving = []
    def check_ply33_and_lb(x):
        # First check ply-33 full win
        ans33, out33 = run_v298(B + [x], W, 2, H + 1, maxnodes=30_000_000, timeout=45)
        if ans33 == "FALSE":
            return (x, "NO_PLY33", -1, [])
        # Count White replies that fail ply-31 (horizon = H-2)
        rem = [y for y in empties if y != x]
        fail_ys = []
        unk_ys = []
        for y in rem:
            ans_y, _ = run_v298(B + [x], W + [y], 1, H - 2, maxnodes=10_000_000, timeout=15)
            if ans_y == "FALSE":
                fail_ys.append(y)
                if len(fail_ys) >= exc:
                    # Already >= current exc count!
                    return (x, f"LB>={len(fail_ys)}({ans33})", len(fail_ys), fail_ys)
            elif ans_y != "TRUE":
                unk_ys.append((y, ans_y))
        return (x, f"PROMISING(ply33={ans33},fail={len(fail_ys)},unk={len(unk_ys)})", len(fail_ys), fail_ys)

    with ThreadPoolExecutor(max_workers=7) as ex:
        for res in ex.map(check_ply33_and_lb, pass_ok):
            surviving.append(res)

    dt = time.time() - t0
    print(f"=== {bp['pathKey']} (ply={bp['ply']}, H={H}, curr_exc={exc}, curr_B={bp['currentBCoord']}) [{dt:.1f}s] ===")
    print(f"  empties={len(empties)}, pass_ok={len(pass_ok)}, pass_unk={len(pass_unk)}")
    if pass_unk:
        print(f"  pass_unk: {[(idx_to_coord(x), a) for x, a in pass_unk[:10]]}")
    promising = [r for r in surviving if r[1].startswith("PROMISING")]
    no33 = sum(1 for r in surviving if r[1] == "NO_PLY33")
    pruned_lb = sum(1 for r in surviving if r[1].startswith("LB>="))
    print(f"  no_ply33={no33}, pruned_lb>={exc}={pruned_lb}, promising={len(promising)}")
    for x, status, lb, fail_ys in promising:
        mark = " <-- CURRENT" if x == bp["currentB"] else " *** NEW CANDIDATE ***"
        print(f"    B:{idx_to_coord(x)}({x}) {status} fail_ys={[idx_to_coord(y) for y in fail_ys]}{mark}")
    sys.stdout.flush()

for bp in targets:
    analyze_node(bp)
