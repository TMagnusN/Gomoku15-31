#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def idx_to_coord(i):
    return chr(65 + (i % 15)) + str((i // 15) + 1)

def run_v298(b_list, w_list, turn, horizon, maxnodes=20_000_000, timeout=8):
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

# after12: 6 B stones, 6 W stones, ply 13, H=19 (ply 31), ply-33 gate: turn=2, H+1=20
B = [112, 126, 141, 158, 113, 99]
W = [128, 98, 143, 97, 95, 127]
H = 19
occ = set(B) | set(W)
empties = [i for i in range(225) if i not in occ]

t0 = time.time()
print(f"Scanning after12 (ply 13, H={H}) ply-33 gate (turn=2, H={H+1}) across ALL {len(empties)} empty squares...", flush=True)

p33_true, p33_false, p33_unk = [], [], []
def check_p33(x):
    ans, out = run_v298(B + [x], W, 2, H + 1, maxnodes=15_000_000, timeout=6)
    return x, ans, out

with ThreadPoolExecutor(max_workers=7) as ex:
    for x, ans, out in ex.map(check_p33, empties):
        if ans == "TRUE": p33_true.append(x)
        elif ans == "FALSE": p33_false.append(x)
        else: p33_unk.append((x, ans))

print(f"Ply-33 quick gate done in {time.time()-t0:.1f}s: true={len(p33_true)}, false={len(p33_false)}, unk={len(p33_unk)}", flush=True)
print("  p33_true:", [f"{idx_to_coord(x)}({x})" for x in p33_true], flush=True)
print("  p33_unk:", [(idx_to_coord(x), x, a) for x, a in p33_unk], flush=True)
