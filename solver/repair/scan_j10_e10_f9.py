#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def run_v298(B, W, t, h, maxnodes=25000000, timeout=15):
    try:
        p = subprocess.run([V298,"--bset",",".join(map(c,B)),"--wset",",".join(map(c,W)),"--turn",str(t),"--horizon",str(h),"--tt-bits","18","--maxnodes",str(maxnodes)], capture_output=True, text=True, timeout=timeout)
        if "answer=TRUE" in p.stdout: return "TRUE"
        if "answer=FALSE" in p.stdout: return "FALSE"
        return "UNK"
    except subprocess.TimeoutExpired:
        return "TIMEOUT"

Bj = [112, 126, 141, 158, 113, 96, 127, 144]
Wj = [128, 98, 143, 97, 95, 111, 155]

def scan_ply17(name, B, W):
    t0 = time.time()
    occ = set(B) | set(W)
    empties = [i for i in range(225) if i not in occ]
    # PASS-gate at H-2=13
    with ThreadPoolExecutor(max_workers=7) as ex:
        res_p = list(ex.map(lambda x: (x, run_v298(B+[x], W, 1, 13, timeout=12)), empties))
    pass_ok = [x for x, r in res_p if r == "TRUE"]
    pass_unk = [(x, r) for x, r in res_p if r not in ("TRUE", "FALSE")]
    print(f"=== {name} (ply 17, H=15) [{time.time()-t0:.1f}s] ===", flush=True)
    print(f"  PASS-gate(H=13): ok={len(pass_ok)}, unk={len(pass_unk)}", flush=True)
    cands = pass_ok + [x for x, _ in pass_unk]
    # Ply-33 gate at turn=2, H=16
    with ThreadPoolExecutor(max_workers=7) as ex:
        res_33 = list(ex.map(lambda x: (x, run_v298(B+[x], W, 2, 16, timeout=20)), cands))
    p33_ok = [x for x, r in res_33 if r == "TRUE"]
    p33_unk = [(x, r) for x, r in res_33 if r not in ("TRUE", "FALSE")]
    print(f"  Ply33-gate(H=16) [{time.time()-t0:.1f}s]: ok={[c(x) for x in p33_ok]}, unk={[(c(x), r) for x, r in p33_unk]}", flush=True)
    # For each p33_ok, count how many White replies fail ply-31 (turn=1, H=13)!
    for x in p33_ok:
        rem = [y for y in empties if y != x]
        with ThreadPoolExecutor(max_workers=7) as ex:
            fails = [y for y, r in zip(rem, ex.map(lambda y: run_v298(B+[x], W+[y], 1, 13, timeout=10), rem)) if r != "TRUE"]
        print(f"    B:{c(x)}({x}) -> fail_ply31({len(fails)})={[c(y) for y in fails[:20]]}", flush=True)

scan_ply17("J10_WE10", Bj, Wj + [139])
scan_ply17("J10_WF9",  Bj, Wj + [125])
