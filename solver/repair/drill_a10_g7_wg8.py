#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"
MIN_EXC = f"{ROOT}/solver/min_exc_v2"

def c(i): return chr(65+(i%15))+str((i//15)+1)

B = [112, 126, 141, 158, 113, 96]
W = [128, 98, 143, 97, 95, 111]
occ = set(B) | set(W)
empties = [i for i in range(225) if i not in occ]

# 1. Quick v298 ply-33 gate (turn=2, H=20, timeout=5s) across ALL 213 Black moves!
def check_v298(x):
    cmd = [V298, "--bset", ",".join(map(c, B+[x])), "--wset", ",".join(map(c, W)),
           "--turn", "2", "--horizon", "20", "--tt-bits", "18", "--maxnodes", "15000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=5)
        out = p.stdout.strip()
        if "answer=TRUE" in out: return x, "TRUE", out
        if "answer=FALSE" in out: return x, "FALSE", out
        return x, "UNK", out
    except subprocess.TimeoutExpired:
        return x, "TIMEOUT", "TIMEOUT"

t0 = time.time()
print("=== Scanning ALL 213 Black moves at after10 + B:G7 + W:G8 (ply 13, H33=20) ===", flush=True)
t_list, f_list, u_list = [], [], []
with ThreadPoolExecutor(max_workers=7) as ex:
    for x, ans, out in ex.map(check_v298, empties):
        if ans == "TRUE": t_list.append(x)
        elif ans == "FALSE": f_list.append(x)
        else: u_list.append(x)

print(f"Done in {time.time()-t0:.1f}s: TRUE={len(t_list)}, FALSE={len(f_list)}, UNK/TO={len(u_list)}", flush=True)
print("  TRUE:", [f"{c(x)}({x})" for x in t_list], flush=True)
print("  UNK/TO:", [f"{c(x)}({x})" for x in u_list], flush=True)

# 2. For all TRUE + UNK/TO moves, test v295 at rem_ply=18 (ply 31, 0 exc!) AND rem_ply=20 (ply 33!)
cands = t_list + u_list
def check_v295(x, rem, sec=10):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B+[x])), "--wset", ",".join(map(c, W)),
           "--turn", "2", "--rem-ply", str(rem), "--tt-bits", "19", "--max-sec", str(sec), "--maxnodes", "5000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+5)
        out = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
        return x, out
    except subprocess.TimeoutExpired:
        return x, "TIMEOUT"

if cands:
    print(f"\n=== Running v295 (rem_ply=18, ply 31) on {len(cands)} candidates (10s each) ===", flush=True)
    with ThreadPoolExecutor(max_workers=7) as ex:
        for x, out in ex.map(lambda x: check_v295(x, 18, 10), cands):
            print(f"  B:{c(x)}({x}) [p31]: {out}", flush=True)
    print(f"\n=== Running v295 (rem_ply=20, ply 33) on {len(cands)} candidates (10s each) ===", flush=True)
    with ThreadPoolExecutor(max_workers=7) as ex:
        for x, out in ex.map(lambda x: check_v295(x, 20, 10), cands):
            print(f"  B:{c(x)}({x}) [p33]: {out}", flush=True)
