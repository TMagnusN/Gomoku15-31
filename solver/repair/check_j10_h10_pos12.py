#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def run_v295(B, W, turn, rem, sec=15):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--rem-ply", str(rem), "--tt-bits", "20", "--max-sec", str(sec), "--maxnodes", "20000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+10)
        line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
        return line
    except subprocess.TimeoutExpired:
        return "TIMEOUT"

def run_v298(B, W, turn, h, sec=5):
    cmd = [V298, "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--horizon", str(h), "--tt-bits", "18", "--maxnodes", "15000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec)
        out = p.stdout.strip()
        if "answer=TRUE" in out: return "TRUE", out
        if "answer=FALSE" in out: return "FALSE", out
        return "UNK", out
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

# 1. PASS-gate on after10+G7/G8+H9/F11 + B:J10(144) at H=15 (ply 31)
print("=== 1. PASS-gate on after10+G7/G8+H9/F11 + B:J10(144) (turn=1, H=15) ===", flush=True)
Bj10 = [112, 126, 141, 158, 113, 96, 127, 144]
Wj10 = [128, 98, 143, 97, 95, 111, 155]
print("  v298:", run_v298(Bj10, Wj10, 1, 15, sec=20), flush=True)

# 2. after08 + B:H10(142) + W:J12(174) and W:F8(110) with v295 (rem_ply=21, 30s)
print("\n=== 2. after08 + B:H10(142) open replies W:J12 & W:F8 (v295 ply-31 rem=21, 30s) ===", flush=True)
B08h10 = [112, 126, 141, 158, 142]
W08 = [128, 98, 143, 97]
with ThreadPoolExecutor(max_workers=2) as ex:
    f1 = ex.submit(run_v295, B08h10, W08 + [174], 1, 21, 30)
    f2 = ex.submit(run_v295, B08h10, W08 + [110], 1, 21, 30)
    print("  W:J12(174):", f1.result(), flush=True)
    print("  W:F8(110) :", f2.result(), flush=True)

# 3. Scan ALL 211 Black moves at pos12_J8__W_J9 (ply 15, H33=18) with v298!
print("\n=== 3. Scanning ALL 211 Black moves at pos12_J8__W_J9 (ply 15, H33=18) ===", flush=True)
Bp = [112, 126, 141, 113, 127, 97, 114]
Wp = [128, 98, 143, 111, 155, 82, 129]
occ = set(Bp) | set(Wp)
empties = [i for i in range(225) if i not in occ]
t0 = time.time()
t_list, f_list, u_list = [], [], []
with ThreadPoolExecutor(max_workers=7) as ex:
    for x, (ans, out) in zip(empties, ex.map(lambda x: run_v298(Bp + [x], Wp, 2, 18, sec=5), empties)):
        if ans == "TRUE": t_list.append(x)
        elif ans == "FALSE": f_list.append(x)
        else: u_list.append(x)

print(f"Done in {time.time()-t0:.1f}s: TRUE={len(t_list)}, FALSE={len(f_list)}, UNK/TO={len(u_list)}", flush=True)
print("  TRUE:", [f"{c(x)}({x})" for x in t_list], flush=True)
print("  UNK/TO:", [f"{c(x)}({x})" for x in u_list], flush=True)

# For TRUE + UNK/TO, run v295 at rem_ply=18 (ply 33) and rem_ply=16 (ply 31) for 6s each!
cands = t_list + u_list
if cands:
    print(f"\n=== v295 rem_ply=16 (ply 31) on {len(cands)} pos12_J8__W_J9 candidates ===", flush=True)
    with ThreadPoolExecutor(max_workers=7) as ex:
        for x, line in zip(cands, ex.map(lambda x: run_v295(Bp + [x], Wp, 2, 16, sec=6), cands)):
            print(f"  B:{c(x)}({x}) [p31]: {line}", flush=True)
    print(f"\n=== v295 rem_ply=18 (ply 33) on {len(cands)} pos12_J8__W_J9 candidates ===", flush=True)
    with ThreadPoolExecutor(max_workers=7) as ex:
        for x, line in zip(cands, ex.map(lambda x: run_v295(Bp + [x], Wp, 2, 18, sec=6), cands)):
            print(f"  B:{c(x)}({x}) [p33]: {line}", flush=True)
