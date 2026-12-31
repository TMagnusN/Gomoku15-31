#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def idx_to_coord(i):
    return chr(65 + (i % 15)) + str((i // 15) + 1)

def run_v298(b_list, w_list, turn, horizon, maxnodes=30_000_000, timeout=20):
    b_str = ",".join(idx_to_coord(i) for i in b_list)
    w_str = ",".join(idx_to_coord(i) for i in w_list)
    cmd = [V298, "--bset", b_str, "--wset", w_str, "--turn", str(turn), "--horizon", str(horizon), "--tt-bits", "19", "--maxnodes", str(maxnodes)]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out = p.stdout.strip()
        if "answer=TRUE" in out: return "TRUE", out
        if "answer=FALSE" in out: return "FALSE", out
        return "UNKNOWN", out
    except subprocess.TimeoutExpired:
        return "TIMEOUT", f"TIMEOUT({timeout}s)"

B = [112, 126, 141, 158, 113, 99, 111, 94, 140]  # after16 + B:F10(140)
W = [128, 98, 143, 97, 95, 127, 96, 110]
occ = set(B) | set(W)
empties = [i for i in range(225) if i not in occ]

t0 = time.time()
fails = []
unks = []
def check_y(y):
    ans, out = run_v298(B, W + [y], 1, 13, maxnodes=25_000_000, timeout=20)
    return y, ans, out

with ThreadPoolExecutor(max_workers=7) as ex:
    for y, ans, out in ex.map(check_y, empties):
        if ans == "FALSE":
            fails.append(y)
        elif ans != "TRUE":
            unks.append((y, ans))

print(f"after16 + B:F10(140) White replies at H=13 [{time.time()-t0:.1f}s]: total={len(empties)}, fail={len(fails)}, unk={len(unks)}")
print("  fails:", [f"{idx_to_coord(y)}({y})" for y in fails])
if unks:
    print("  unks:", [(idx_to_coord(y), a) for y, a in unks])
