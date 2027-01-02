#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def near_k(stones, occ, k=2):
    res = set()
    for s in stones:
        r0, c0 = divmod(s, 15)
        for dr in range(-k, k+1):
            for dc in range(-k, k+1):
                r, cc = r0 + dr, c0 + dc
                if 0 <= r < 15 and 0 <= cc < 15:
                    idx = r * 15 + cc
                    if idx not in occ:
                        res.add(idx)
    return sorted(res)

def run_v295(B, W, turn, rem, sec=1):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--rem-ply", str(rem), "--tt-bits", "18", "--max-sec", str(sec), "--maxnodes", "3000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+5)
        line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
        if "STATUS=PROVED" in line or "pn=0 " in line: return "PROVED", line
        if "STATUS=DISPROVED" in line or "STATUS=BOUNDED_FAIL" in line or "dn=0 " in line: return "DISPROVED", line
        return "OPEN", line
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

# 1. Verify ALL 216 White replies to alternative08 + B:H9(127) at rem_ply=21 (ply 31, sec=1)
Balt08 = [112, 126, 141, 113, 127]
Walt08 = [128, 98, 143, 111]
occ = set(Balt08) | set(Walt08)
emp = [i for i in range(225) if i not in occ]
t0 = time.time()
non_p = []
with ThreadPoolExecutor(max_workers=7) as ex:
    for y, (st, line) in zip(emp, ex.map(lambda y: run_v295(Balt08, Walt08+[y], 1, 21, 1), emp)):
        if st != "PROVED":
            non_p.append((y, st))
print(f"=== alternative08 + B:H9(127) [{time.time()-t0:.1f}s]: PROVED={len(emp)-len(non_p)}/{len(emp)}, open({len(non_p)})={[c(y) for y, _ in non_p[:20]]} ===", flush=True)

# 2. Scan ALL near2 Black moves at alt10 + B:H11(157) + W:H10(142) (ply 13, rem_ply=18 for p31)
B13 = [112, 126, 141, 113, 127, 157]
W13 = [128, 98, 143, 111, 155, 142]
occ13 = set(B13) | set(W13)
cands13 = near_k(occ13, occ13, k=2)
t0 = time.time()
# First check PASS(rem=17, sec=1)
pass_ok = []
with ThreadPoolExecutor(max_workers=7) as ex:
    for x, (st, _) in zip(cands13, ex.map(lambda x: run_v295(B13+[x], W13, 1, 17, 1), cands13)):
        if st == "PROVED":
            pass_ok.append(x)
print(f"\n=== alt10 + B:H11 + W:H10 (ply 13) [{time.time()-t0:.1f}s]: near2={len(cands13)}, pass_ok(p31)={len(pass_ok)} ===", flush=True)

# For each pass_ok move, count open White replies at rem=17 (ply 31, sec=1)!
results = []
for x in pass_ok:
    occ_x = occ13 | {x}
    emp_x = [i for i in range(225) if i not in occ_x]
    with ThreadPoolExecutor(max_workers=7) as ex:
        op = [y for y, (st, _) in zip(emp_x, ex.map(lambda y: run_v295(B13+[x], W13+[y], 1, 17, 1), emp_x)) if st != "PROVED"]
    results.append((len(op), x, op))
results.sort()
for cnt, x, op in results[:12]:
    print(f"  B:{c(x)}({x:3d}) -> open_p31={cnt:3d} {[c(y) for y in op[:10]]}", flush=True)
    if cnt == 0:
        print(f"  *** ZERO EXCEPTIONS PLY-31 WIN FOUND AT alt10 + B:H11 + W:H10 + B:{c(x)}!! ***", flush=True)
