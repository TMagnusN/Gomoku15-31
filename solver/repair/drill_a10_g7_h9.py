#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

B = [112, 126, 141, 158, 113, 96, 127]
W = [128, 98, 143, 97, 95, 111]
occ = set(B) | set(W)
empties = [i for i in range(225) if i not in occ]

def check_v295(b_list, w_list, turn, rem_ply, sec=2):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, b_list)), "--wset", ",".join(map(c, w_list)),
           "--turn", str(turn), "--rem-ply", str(rem_ply), "--tt-bits", "18", "--max-sec", str(sec), "--maxnodes", "5000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+5)
        out = p.stdout.strip()
        if "STATUS=PROVED" in out or "pn=0 " in out: return "PROVED", out.splitlines()[-1]
        if "STATUS=DISPROVED" in out or "dn=0 " in out: return "DISPROVED", out.splitlines()[-1]
        return "OPEN", out.splitlines()[-1] if out else ""
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

t0 = time.time()
print(f"Checking ALL {len(empties)} White replies to after10 + B:G7 + W:G8 + B:H9 at ply-31 (rem=17, sec=2)...", flush=True)
proved, disproved, open_ys = [], [], []
with ThreadPoolExecutor(max_workers=7) as ex:
    for y, (st, line) in zip(empties, ex.map(lambda y: check_v295(B, W + [y], 1, 17, sec=2), empties)):
        if st == "PROVED": proved.append(y)
        elif st == "DISPROVED": disproved.append((y, line))
        else: open_ys.append((y, line))

print(f"Done in {time.time()-t0:.1f}s: PROVED={len(proved)}, DISPROVED={len(disproved)}, OPEN={len(open_ys)}", flush=True)
for y, line in disproved:
    print(f"  DISPROVED W:{c(y)}({y}): {line}", flush=True)
for y, line in open_ys:
    print(f"  OPEN      W:{c(y)}({y}): {line}", flush=True)

# For all DISPROVED + OPEN replies, also check ply-33 (rem=19, sec=5) AND exact v298 (turn=1, H=17 and H=19)!
rem_ys = [y for y, _ in disproved] + [y for y, _ in open_ys]
if rem_ys:
    print(f"\nChecking {len(rem_ys)} non-proved White replies at ply-33 (rem=19, sec=5)...", flush=True)
    with ThreadPoolExecutor(max_workers=7) as ex:
        for y, (st, line) in zip(rem_ys, ex.map(lambda y: check_v295(B, W + [y], 1, 19, sec=5), rem_ys)):
            print(f"  W:{c(y)}({y}) [p33]: {st} | {line}", flush=True)
