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

def run_v295(B, W, turn, rem, sec=2):
    cmd = [V295, "--attacker", "1", "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--rem-ply", str(rem), "--tt-bits", "18", "--max-sec", str(sec), "--maxnodes", "3000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+5)
        out = p.stdout.strip()
        line = out.splitlines()[-1] if out else ""
        if "STATUS=PROVED" in line or "pn=0 " in line: return "PROVED", line
        if "STATUS=DISPROVED" in line or "STATUS=BOUNDED_FAIL" in line or "dn=0 " in line: return "DISPROVED", line
        return "OPEN", line
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "TIMEOUT"

Bp = [112, 126, 141, 113, 127, 97, 114]
Wp = [128, 98, 143, 111, 155, 82, 129]

cases = [
    ("H11_H10", Bp + [157], Wp + [142]),
    ("K6_J7",   Bp + [85],  Wp + [99]),
    ("J7_K6",   Bp + [99],  Wp + [85]),
    ("K8_L8",   Bp + [115], Wp + [116]),
    ("L8_K8",   Bp + [116], Wp + [115]),
]

for name, B, W in cases:
    t0 = time.time()
    occ = set(B) | set(W)
    cands = near_k(occ, occ, k=2)
    # Step 1: Fast PASS-gate via v295 (turn=1, rem=13, sec=1) -> finds all moves that have a ply-31 PASS VCT!
    pass_ok = []
    with ThreadPoolExecutor(max_workers=7) as ex:
        for x, (st, line) in zip(cands, ex.map(lambda x: run_v295(B+[x], W, 1, 13, sec=1), cands)):
            if st == "PROVED":
                pass_ok.append(x)
    # Step 2: On pass_ok, test ply-33 VCT (turn=2, rem=16, sec=3) AND ply-31 VCT (turn=2, rem=14, sec=2)!
    p31_hits = []
    p33_hits = []
    p33_close = []
    with ThreadPoolExecutor(max_workers=7) as ex:
        for x, (st, line) in zip(pass_ok, ex.map(lambda x: run_v295(B+[x], W, 2, 16, sec=3), pass_ok)):
            if st == "PROVED":
                p33_hits.append((x, line))
            elif st == "OPEN":
                pn = 999999
                dn = 0
                if "pn=" in line:
                    try:
                        pn = int(line.split("pn=")[1].split()[0])
                        dn = int(line.split("dn=")[1].split()[0])
                    except: pass
                if pn <= 10 and dn >= 50:
                    p33_close.append((pn, dn, x, line))
    p33_close.sort()
    print(f"=== pos12 + {name} [{time.time()-t0:.1f}s] near2={len(cands)}, pass_ok={len(pass_ok)}, p33_PROVED={len(p33_hits)}, close={len(p33_close)} ===", flush=True)
    for x, line in p33_hits:
        print(f"  *** P33 PROVED B:{c(x)}({x}): {line}", flush=True)
        # Immediately count how many White replies fail ply-31 (rem=13, sec=1)!
        occ2 = occ | {x}
        emp2 = [i for i in range(225) if i not in occ2]
        with ThreadPoolExecutor(max_workers=7) as ex2:
            non_p = [y for y, (st2, _) in zip(emp2, ex2.map(lambda y: run_v295(B+[x], W+[y], 1, 13, sec=1), emp2)) if st2 != "PROVED"]
        print(f"      -> ply31 White replies: {len(emp2)-len(non_p)}/{len(emp2)} PROVED, open({len(non_p)})={[c(y) for y in non_p[:20]]}", flush=True)
    for pn, dn, x, line in p33_close[:5]:
        print(f"  close B:{c(x)}({x}): pn={pn} dn={dn} | {line}", flush=True)
