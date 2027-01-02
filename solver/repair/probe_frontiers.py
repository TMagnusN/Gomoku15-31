#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def run_v295(B, W, turn, rem, sec=20):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--rem-ply", str(rem), "--tt-bits", "19", "--max-sec", str(sec), "--maxnodes", "15000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+10)
        line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
        if "STATUS=PROVED" in line or "pn=0 " in line: return "PROVED", line
        if "STATUS=DISPROVED" in line or "STATUS=BOUNDED_FAIL" in line or "dn=0 " in line: return "DISPROVED", line
        return "OPEN", line
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

# 1. F9_WE8 and F9_WI12 at rem=13 (p31) and rem=15 (p33), 25s each
Bp = [112, 126, 141, 113, 127, 97, 114, 157, 125]
Wp = [128, 98, 143, 111, 155, 82, 129, 142]

# 2. alt10 = alternative08 + B:H9(127) + W:F11(155)
Balt10 = [112, 126, 141, 113, 127]
Walt10 = [128, 98, 143, 111, 155]

print("=== 1. v295 on F9_WE8, F9_WI12, alt10+H10/H11 ===", flush=True)
tasks = [
    ("F9_WE8_p31",      Bp, Wp + [109], 1, 13, 25),
    ("F9_WE8_p33",      Bp, Wp + [109], 1, 15, 25),
    ("F9_WI12_p31",     Bp, Wp + [173], 1, 13, 25),
    ("F9_WI12_p33",     Bp, Wp + [173], 1, 15, 25),
    ("alt10_H10_H11_31",Balt10+[142], Walt10+[157], 1, 19, 25),
    ("alt10_H10_H11_33",Balt10+[142], Walt10+[157], 1, 21, 25),
    ("alt10_H11_31",    Balt10+[157], Walt10,       2, 20, 25),
]
with ThreadPoolExecutor(max_workers=7) as ex:
    futs = [(t[0], ex.submit(run_v295, *t[1:])) for t in tasks]
    for name, f in futs:
        st, line = f.result()
        print(f"  {name:18s}: [{st:9s}] {line}", flush=True)

# 2. Check ALL 214 White replies of alt10 + B:H10(142) and alt10 + B:H11(157) at rem=19 (ply 31, sec=1)
for bx in [142, 157]:
    t0 = time.time()
    B = Balt10 + [bx]
    occ = set(B) | set(Walt10)
    emp = [i for i in range(225) if i not in occ]
    pst, pline = run_v295(B, Walt10, 1, 19, 3)
    print(f"\n=== alt10 + B:{c(bx)}({bx}) PASS(p31,rem=19): {pst} | {pline} ===", flush=True)
    if pst == "PROVED":
        non_p = []
        with ThreadPoolExecutor(max_workers=7) as ex:
            for y, (st, line) in zip(emp, ex.map(lambda y: run_v295(B, Walt10+[y], 1, 19, 1), emp)):
                if st != "PROVED":
                    non_p.append((y, st))
        print(f"  [{time.time()-t0:.1f}s] PROVED={len(emp)-len(non_p)}/{len(emp)}, open({len(non_p)})={[c(y) for y, _ in non_p[:20]]}", flush=True)
