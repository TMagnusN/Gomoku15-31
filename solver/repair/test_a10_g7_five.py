#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"
MIN_EXC = f"{ROOT}/solver/min_exc_v2"

def c(i): return chr(65+(i%15))+str((i//15)+1)

B0 = [112, 126, 141, 158, 113, 96, 127]
W0 = [128, 98, 143, 97, 95, 111, 155]

cases = [
    ("H10_F8",  B0 + [142], W0 + [110]),
    ("F8_H10",  B0 + [110], W0 + [142]),
    ("F9_H10",  B0 + [125], W0 + [142]),
    ("H11_H10", B0 + [157], W0 + [142]),
    ("J7_K6",   B0 + [99],  W0 + [85]),
]

# Also check H12(172) and J12(174) and E10(139) later if needed!
def run_v295(name, B, W, rem, sec):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", "1", "--rem-ply", str(rem), "--tt-bits", "20", "--max-sec", str(sec), "--maxnodes", "20000000"]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+15)
    return name, rem, p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""

def run_min_exc(name, B, W):
    cmd = [MIN_EXC, name, "1", "30", "80000000", ",".join(map(str, B)), ",".join(map(str, W))]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
    return name, p.stdout.strip()

print("=== Running v295 (rem=15, ply 31) for 25s each on all 5 ply-17 positions ===", flush=True)
with ThreadPoolExecutor(max_workers=5) as ex:
    futs = [ex.submit(run_v295, name, B, W, 15, 25) for name, B, W in cases]
    for f in futs:
        name, rem, line = f.result()
        print(f"  v295(p31) {name:10s}: {line}", flush=True)

print("\n=== Running min_exc_v2 (ek=1, lim=30) on all 5 ply-17 positions ===", flush=True)
with ThreadPoolExecutor(max_workers=5) as ex:
    futs = [ex.submit(run_min_exc, name, B, W) for name, B, W in cases]
    for f in futs:
        name, out = f.result()
        print(f"  {out}", flush=True)
