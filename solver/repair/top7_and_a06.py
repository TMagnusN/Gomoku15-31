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

def run_v295(B, W, turn, rem, sec=30):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--rem-ply", str(rem), "--tt-bits", "20", "--max-sec", str(sec), "--maxnodes", "20000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+10)
        out = p.stdout.strip()
        line = out.splitlines()[-1] if out else ""
        if "STATUS=PROVED" in line or "pn=0 " in line: return "PROVED", line
        if "STATUS=DISPROVED" in line or "STATUS=BOUNDED_FAIL" in line or "dn=0 " in line: return "DISPROVED", line
        return "OPEN", line
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

Bp = [112, 126, 141, 113, 127, 97, 114]
Wp = [128, 98, 143, 111, 155, 82, 129]

top7 = [
    ("H11_H10 + B:J13", Bp + [157, 189], Wp + [142]),
    ("H11_H10 + B:F9",  Bp + [157, 125], Wp + [142]),
    ("H11_H10 + B:E8",  Bp + [157, 109], Wp + [142]),
    ("H11_H10 + B:I12", Bp + [157, 173], Wp + [142]),
    ("K8_L8   + B:F9",  Bp + [115, 125], Wp + [116]),
    ("J7_K6   + B:F9",  Bp + [99,  125], Wp + [85]),
    ("K6_J7   + B:F9",  Bp + [85,  125], Wp + [99]),
]

print("=== 1. Testing top 7 pos12 ply-17 close hits (v295 ply-33 rem=16, 35s each) ===", flush=True)
with ThreadPoolExecutor(max_workers=7) as ex:
    futs = [(name, B, W, ex.submit(run_v295, B, W, 2, 16, 35)) for name, B, W in top7]
    for name, B, W, f in futs:
        st, line = f.result()
        print(f"  {name:18s}: [{st:9s}] {line}", flush=True)
        if st == "PROVED":
            # Immediately check White replies at ply 31 (rem=13)!
            occ = set(B) | set(W)
            emp = [i for i in range(225) if i not in occ]
            with ThreadPoolExecutor(max_workers=7) as ex2:
                non_p = [y for y, (st2, _) in zip(emp, ex2.map(lambda y: run_v295(B, W+[y], 1, 13, 1), emp)) if st2 != "PROVED"]
            print(f"    *** PROVED P33! ply31 White replies: {len(emp)-len(non_p)}/{len(emp)} PROVED, open({len(non_p)})={[c(y) for y in non_p[:20]]}", flush=True)

# 2. Scan after06 (ply 7) all near2 moves with v295 (rem_ply=24 ply-31, 4s each)
print("\n=== 2. Scanning after06 (ply 7) all near2 moves (v295 ply-31 rem=24, 4s each) ===", flush=True)
B06 = [112, 126, 141]
W06 = [128, 98, 143]
occ06 = set(B06) | set(W06)
cands06 = near_k(occ06, occ06, k=2)
res06 = []
with ThreadPoolExecutor(max_workers=7) as ex:
    for x, (st, line) in zip(cands06, ex.map(lambda x: run_v295(B06+[x], W06, 2, 24, 4), cands06)):
        pn, dn = 999999, 0
        if "pn=" in line:
            try:
                pn = int(line.split("pn=")[1].split()[0])
                dn = int(line.split("dn=")[1].split()[0])
            except: pass
        res06.append((pn, -dn, st, x, line))
res06.sort()
print(f"after06 near2={len(cands06)}. Top 12 by pn:", flush=True)
for pn, ndn, st, x, line in res06[:12]:
    print(f"  B:{c(x)}({x:3d}) [{st:9s}] {line}", flush=True)
