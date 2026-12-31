#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def run_v295(B, W, turn, rem, sec=1):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--rem-ply", str(rem), "--tt-bits", "18", "--max-sec", str(sec), "--maxnodes", "2000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+5)
        line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
        if "STATUS=PROVED" in line or "pn=0 " in line: return "PROVED", line
        if "STATUS=DISPROVED" in line or "STATUS=BOUNDED_FAIL" in line or "dn=0 " in line: return "DISPROVED", line
        return "OPEN", line
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

def run_v298(B, W, turn, h, sec=15):
    cmd = [V298, "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--horizon", str(h), "--tt-bits", "19", "--maxnodes", "30000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec)
        out = p.stdout.strip()
        if "answer=TRUE" in out: return "TRUE", out
        if "answer=FALSE" in out: return "FALSE", out
        return "UNK", out
    except subprocess.TimeoutExpired:
        return "TIMEOUT", f"TIMEOUT({sec}s)"

Bp = [112, 126, 141, 113, 127, 97, 114]
Wp = [128, 98, 143, 111, 155, 82, 129]

cases = [
    ("H11_H10 + B:F9",  Bp + [157, 125], Wp + [142]),
    ("H11_H10 + B:I12", Bp + [157, 173], Wp + [142]),
    ("H11_H10 + B:J13", Bp + [157, 189], Wp + [142]),
    ("K8_L8   + B:F9",  Bp + [115, 125], Wp + [116]),
]

for name, B, W in cases:
    t0 = time.time()
    occ = set(B) | set(W)
    emp = [i for i in range(225) if i not in occ]
    # Check ALL 208 White replies at ply-31 (rem=13) with v295 (1s)
    non_p = []
    with ThreadPoolExecutor(max_workers=7) as ex:
        for y, (st, line) in zip(emp, ex.map(lambda y: run_v295(B, W+[y], 1, 13, 1), emp)):
            if st != "PROVED":
                non_p.append((y, st))
    print(f"=== {name} [{time.time()-t0:.1f}s] p31 PROVED={len(emp)-len(non_p)}/{len(emp)}, open({len(non_p)})={[c(y) for y, _ in non_p[:20]]} ===", flush=True)
    # Now check those open replies at ply-33 (H=15) with EXACT v298!
    if len(non_p) <= 20:
        with ThreadPoolExecutor(max_workers=7) as ex:
            for (y, _), (ans, out) in zip(non_p, ex.map(lambda t: run_v298(B, W+[t[0]], 1, 15, 15), non_p)):
                print(f"    W:{c(y)}({y}) [p33 H=15]: {ans} | {out[:100]}", flush=True)
