#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"
MIN_EXC = f"{ROOT}/solver/min_exc_v2"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def run_v298(name, B, W, turn, h, sec=60):
    cmd = [V298, "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--horizon", str(h), "--tt-bits", "20", "--maxnodes", "150000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec)
        return name, p.stdout.strip()
    except subprocess.TimeoutExpired:
        return name, f"TIMEOUT({sec}s)"

def run_min_exc(name, B, W, lim=30):
    cmd = [MIN_EXC, name, "1", str(lim), "80000000", ",".join(map(str, B)), ",".join(map(str, W))]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=45)
        return name, p.stdout.strip()
    except subprocess.TimeoutExpired:
        return name, "TIMEOUT(45s)"

# Part A: after10+G7/G8+H9/F11 + B:J10(144) -> 4 open W replies: F8(110), F9(125), E10(139), H12(172)
Bj = [112, 126, 141, 158, 113, 96, 127, 144]
Wj = [128, 98, 143, 97, 95, 111, 155]

# Part B: pos12_J8__W_J9 -> 5 single-reply ply-17 positions
Bp = [112, 126, 141, 113, 127, 97, 114]
Wp = [128, 98, 143, 111, 155, 82, 129]

tasks_v298 = [
    ("J10_WF8_p33",  Bj, Wj + [110], 1, 17, 60),
    ("J10_WH12_p33", Bj, Wj + [172], 1, 17, 60),
    ("J10_WE10_p31", Bj, Wj + [139], 1, 15, 30),
    ("J10_WF8_p31",  Bj, Wj + [110], 1, 15, 30),
    ("J10_WH12_p31", Bj, Wj + [172], 1, 15, 30),
    ("pos12_K6_J7_p33",  Bp + [85],  Wp + [99],  1, 17, 45),
    ("pos12_J7_K6_p33",  Bp + [99],  Wp + [85],  1, 17, 45),
]

print("=== Batch 1: v298 exact checks on J10 (F8, H12, E10) & pos12 (K6/J7, J7/K6) ===", flush=True)
with ThreadPoolExecutor(max_workers=7) as ex:
    futs = [ex.submit(run_v298, *t) for t in tasks_v298]
    for f in futs:
        name, out = f.result()
        print(f"  {name:18s}: {out}", flush=True)

tasks_v298_2 = [
    ("pos12_K8_L8_p33",  Bp + [115], Wp + [116], 1, 17, 45),
    ("pos12_L8_K8_p33",  Bp + [116], Wp + [115], 1, 17, 45),
    ("pos12_H11_H10_p33",Bp + [157], Wp + [142], 1, 17, 45),
    ("J10_WF9_exc",      Bj, Wj + [125], "min_exc", 30, 45),
    ("J10_WE10_exc",     Bj, Wj + [139], "min_exc", 30, 45),
    ("J10_WF8_exc",      Bj, Wj + [110], "min_exc", 30, 45),
    ("J10_WH12_exc",     Bj, Wj + [172], "min_exc", 30, 45),
]
print("\n=== Batch 2: pos12 (K8/L8, L8/K8, H11/H10) & min_exc_v2 on J10 replies ===", flush=True)
with ThreadPoolExecutor(max_workers=7) as ex:
    futs = []
    for t in tasks_v298_2:
        if t[3] == "min_exc":
            futs.append(ex.submit(run_min_exc, t[0], t[1], t[2], t[4]))
        else:
            futs.append(ex.submit(run_v298, *t))
    for f in futs:
        name, out = f.result()
        print(f"  {name:18s}: {out}", flush=True)
