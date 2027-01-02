#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

B = [112, 126, 141, 158, 113, 96]
W = [128, 98, 143, 97, 95]
occ = set(B) | set(W)
empties = [i for i in range(225) if i not in occ]

def check_v295(b_list, w_list, turn, rem_ply, sec=4):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, b_list)), "--wset", ",".join(map(c, w_list)),
           "--turn", str(turn), "--rem-ply", str(rem_ply), "--tt-bits", "18", "--max-sec", str(sec), "--maxnodes", "5000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+5)
        out = p.stdout.strip()
        if "STATUS=PROVED" in out or "pn=0 " in out:
            return "PROVED", out
        if "STATUS=DISPROVED" in out or "dn=0 " in out:
            return "DISPROVED", out
        return "OPEN", out
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

t0 = time.time()
print("=== Checking PASS on after10 + B:G7(96) (turn=1, rem_ply=19) ===", flush=True)
st, out = check_v295(B, W, 1, 19, sec=10)
print(f"  PASS: {st} | {out.splitlines()[-1] if out else ''}", flush=True)

print(f"=== Checking ALL {len(empties)} White replies to after10 + B:G7(96) (turn=1, rem_ply=19, sec=2) ===", flush=True)
proved, disproved, open_ys = [], [], []
with ThreadPoolExecutor(max_workers=7) as ex:
    for y, (st, out) in zip(empties, ex.map(lambda y: check_v295(B, W + [y], 1, 19, sec=2), empties)):
        if st == "PROVED": proved.append(y)
        elif st == "DISPROVED": disproved.append((y, out.splitlines()[-1] if out else ""))
        else: open_ys.append((y, out.splitlines()[-1] if out else ""))

print(f"Done in {time.time()-t0:.1f}s: PROVED={len(proved)}, DISPROVED={len(disproved)}, OPEN={len(open_ys)}", flush=True)
for y, line in disproved:
    print(f"  DISPROVED W:{c(y)}({y}): {line}", flush=True)
for y, line in open_ys[:25]:
    print(f"  OPEN      W:{c(y)}({y}): {line}", flush=True)
if len(open_ys) > 25:
    print(f"  ... ({len(open_ys)-25} more OPEN)", flush=True)

# Also check the 9 non-mainline after08 survivors with v295 (turn=2, rem_ply=22, sec=10)
B08 = [112, 126, 141, 158]
W08 = [128, 98, 143, 97]
a08_cands = [83, 96, 99, 109, 110, 142, 157, 173, 174]
print("\n=== Checking 9 non-mainline after08 survivors (turn=2, rem_ply=22, sec=10) ===", flush=True)
with ThreadPoolExecutor(max_workers=7) as ex:
    for x, (st, out) in zip(a08_cands, ex.map(lambda x: check_v295(B08 + [x], W08, 2, 22, sec=10), a08_cands)):
        line = out.splitlines()[-1] if out else ""
        print(f"  after08 + B:{c(x)}({x}): {st} | {line}", flush=True)
