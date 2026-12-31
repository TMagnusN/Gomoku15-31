#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def run_v295(B, W, turn, rem, sec=4):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--rem-ply", str(rem), "--tt-bits", "18", "--max-sec", str(sec), "--maxnodes", "5000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+5)
        out = p.stdout.strip()
        line = out.splitlines()[-1] if out else ""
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

# 1. Refute B_J10 at after10+G7/G8+H9/F11 by checking key White replies at H=17 (ply 33)
print("=== 1. Checking refuting White replies to after10+G7/G8+H9/F11 + B:J10(144) (H33=17) ===", flush=True)
Bj10 = [112, 126, 141, 158, 113, 96, 127, 144]
Wj10 = [128, 98, 143, 97, 95, 111, 155]
test_ws = [142, 110, 125, 157, 139, 156, 129, 114, 159, 99, 85, 83, 172, 140]
refuted = False
with ThreadPoolExecutor(max_workers=7) as ex:
    for y, (ans, out) in zip(test_ws, ex.map(lambda y: run_v298(Bj10, Wj10 + [y], 1, 17, sec=15), test_ws)):
        if ans == "FALSE":
            print(f"  REFUTED by W:{c(y)}({y})! {out}", flush=True)
            refuted = True
if not refuted:
    print("  Not refuted in quick test_ws (need deeper check)", flush=True)

# 2. Check White replies of after08 + B:H10(142) and after08 + B:F8(110) at rem_ply=21 (ply 31, sec=2)
B08 = [112, 126, 141, 158]
W08 = [128, 98, 143, 97]
for bx in [142, 110]:
    t0 = time.time()
    B = B08 + [bx]
    occ = set(B) | set(W08)
    empties = [i for i in range(225) if i not in occ]
    pst, pline = run_v295(B, W08, 1, 21, sec=5)
    print(f"\n=== 2. after08 + B:{c(bx)}({bx}) PASS(p31,rem=21): {pst} | {pline} ===", flush=True)
    if pst == "PROVED":
        proved, disproved, open_ys = [], [], []
        with ThreadPoolExecutor(max_workers=7) as ex:
            for y, (st, line) in zip(empties, ex.map(lambda y: run_v295(B, W08 + [y], 1, 21, sec=1), empties)):
                if st == "PROVED": proved.append(y)
                elif st == "DISPROVED": disproved.append((y, line))
                else: open_ys.append((y, line))
        print(f"  [{time.time()-t0:.1f}s] PROVED={len(proved)}/{len(empties)}, DISPROVED={len(disproved)}, OPEN={len(open_ys)}", flush=True)
        for y, line in disproved[:10]:
            print(f"    DISPROVED W:{c(y)}({y}): {line}", flush=True)
        for y, line in open_ys[:15]:
            print(f"    OPEN      W:{c(y)}({y}): {line}", flush=True)

# 3. Rank all 38 alternative08 survivors with v295 (rem_ply=22, ply 31, sec=4)
Balt = [112, 126, 141, 113]
Walt = [128, 98, 143, 111]
alt_cands = [64, 65, 69, 79, 80, 83, 92, 93, 94, 95, 96, 97, 99, 108, 109, 110, 114, 123, 124, 125, 127, 129, 130, 131, 137, 138, 139, 140, 154, 155, 156, 159, 168, 171, 172, 173, 174, 175]
print(f"\n=== 3. Ranking {len(alt_cands)} alternative08 survivors (v295 ply-31 rem=22, sec=4) ===", flush=True)
t0 = time.time()
alt_res = []
with ThreadPoolExecutor(max_workers=7) as ex:
    for x, (st, line) in zip(alt_cands, ex.map(lambda x: run_v295(Balt + [x], Walt, 2, 22, sec=4), alt_cands)):
        pn = 999999999
        if "pn=" in line:
            try: pn = int(line.split("pn=")[1].split()[0])
            except: pass
        alt_res.append((pn, st, x, line))
alt_res.sort()
print(f"Done in {time.time()-t0:.1f}s. Top 15 by pn:", flush=True)
for pn, st, x, line in alt_res[:15]:
    print(f"  B:{c(x)}({x:3d}) [{st:9s}] {line}", flush=True)
print(f"Total PROVED={sum(1 for r in alt_res if r[1]=='PROVED')}, DISPROVED={sum(1 for r in alt_res if r[1]=='DISPROVED')}, OPEN={sum(1 for r in alt_res if r[1]=='OPEN')}", flush=True)
