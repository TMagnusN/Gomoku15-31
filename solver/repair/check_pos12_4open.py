#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"
MIN_EXC = f"{ROOT}/solver/min_exc_v2"

def c(i): return chr(65+(i%15))+str((i//15)+1)

Bp = [112, 126, 141, 113, 127, 97, 114, 157]
Wp = [128, 98, 143, 111, 155, 82, 129, 142]

cases = [
    ("F9_WE8",   Bp + [125], Wp + [109]),
    ("F9_WI12",  Bp + [125], Wp + [173]),
    ("I12_WF9",  Bp + [173], Wp + [125]),
    ("I12_WJ13", Bp + [173], Wp + [189]),
]

def run_min_exc(name, B, W):
    cmd = [MIN_EXC, name, "1", "30", "120000000", ",".join(map(str, B)), ",".join(map(str, W))]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
    return name, p.stdout.strip()

def run_v298(name, B, W, h):
    cmd = [V298, "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", "1", "--horizon", str(h), "--tt-bits", "20", "--maxnodes", "120000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        return name, h, p.stdout.strip()
    except subprocess.TimeoutExpired:
        return name, h, "TIMEOUT(60s)"

print("=== Running min_exc_v2 (ek=1, lim=30) + v298 (H=15, ply 33) on all 4 ply-19 positions ===", flush=True)
with ThreadPoolExecutor(max_workers=7) as ex:
    f_me = [ex.submit(run_min_exc, n, B, W) for n, B, W in cases]
    f_v8 = [ex.submit(run_v298, n, B, W, 15) for n, B, W in cases]
    for f in f_me:
        n, out = f.result()
        print(f"  MIN_EXC {n:10s}: {out}", flush=True)
    for f in f_v8:
        n, h, out = f.result()
        print(f"  V298(15) {n:9s}: {out}", flush=True)
