#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

B0 = [112, 126, 141, 158, 113, 96, 127]
W0 = [128, 98, 143, 97, 95, 111, 155]

def check_v295(b_list, w_list, turn, rem_ply, sec=2):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, b_list)), "--wset", ",".join(map(c, w_list)),
           "--turn", str(turn), "--rem-ply", str(rem_ply), "--tt-bits", "18", "--max-sec", str(sec), "--maxnodes", "3000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+5)
        out = p.stdout.strip()
        if "STATUS=PROVED" in out or "pn=0 " in out: return "PROVED", out.splitlines()[-1]
        if "STATUS=DISPROVED" in out or "dn=0 " in out: return "DISPROVED", out.splitlines()[-1]
        return "OPEN", out.splitlines()[-1] if out else ""
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

cands = [142, 110, 125, 157, 69, 99] # H10, F8, F9, H11, J5, J7

for bx in cands:
    t0 = time.time()
    B = B0 + [bx]
    # First check PASS at rem_ply=15 (ply 31)
    pst, pline = check_v295(B, W0, 1, 15, sec=5)
    print(f"=== B:{c(bx)}({bx}) PASS(rem=15): {pst} | {pline} ===", flush=True)
    if pst != "PROVED":
        continue
    occ = set(B) | set(W0)
    empties = [i for i in range(225) if i not in occ]
    proved, disproved, open_ys = [], [], []
    with ThreadPoolExecutor(max_workers=7) as ex:
        for y, (st, line) in zip(empties, ex.map(lambda y: check_v295(B, W0 + [y], 1, 15, sec=1), empties)):
            if st == "PROVED": proved.append(y)
            elif st == "DISPROVED": disproved.append((y, line))
            else: open_ys.append((y, line))
    print(f"  [{time.time()-t0:.1f}s] PROVED={len(proved)}/{len(empties)}, DISPROVED={len(disproved)}, OPEN={len(open_ys)}", flush=True)
    for y, line in disproved[:10]:
        print(f"    DISPROVED W:{c(y)}({y}): {line}", flush=True)
    for y, line in open_ys[:15]:
        print(f"    OPEN      W:{c(y)}({y}): {line}", flush=True)
