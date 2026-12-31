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

memo = {}

def exact_cost(B, W, H, limit, depth=0):
    if limit <= 0: return None
    key = (frozenset(B), frozenset(W), H)
    if key in memo:
        val = memo[key]
        if val is None or val[0] >= limit: return None
        return val
    if run_v298(B, W, 1, H) == "TRUE":
        memo[key] = (0, None)
        return (0, None)
    if limit == 1: return None
    if H == 1:
        if run_v298(B, W, 1, 3) == "TRUE":
            memo[key] = (1, "LAST")
            return (1, "LAST")
        return None
    occ = set(B) | set(W)
    empties = [i for i in range(225) if i not in occ]
    with ThreadPoolExecutor(max_workers=7) as ex:
        pass_ok = [x for x, r in zip(empties, ex.map(lambda x: run_v298(B+[x], W, 1, H-2, timeout=12), empties)) if r != "FALSE"]
    with ThreadPoolExecutor(max_workers=7) as ex:
        p33_ok = [x for x, r in zip(pass_ok, ex.map(lambda x: run_v298(B+[x], W, 2, H+1, timeout=20), pass_ok)) if r == "TRUE"]
    best = None
    for x in p33_ok:
        rem = [y for y in empties if y != x]
        with ThreadPoolExecutor(max_workers=7) as ex:
            fail_ys = [y for y, r in zip(rem, ex.map(lambda y: run_v298(B+[x], W+[y], 1, H-2, timeout=12), rem)) if r != "TRUE"]
        if len(fail_ys) >= limit:
            continue
        total = 0
        ok = True
        for y in fail_ys:
            sub = exact_cost(B+[x], W+[y], H-2, limit - total, depth+1)
            if sub is None:
                ok = False
                break
            total += sub[0]
            if total >= limit:
                ok = False
                break
        if ok and total < limit:
            limit = total
            best = (total, c(x))
            if limit == 0: break
    if best is not None:
        memo[key] = best
    return best

Bj = [112, 126, 141, 158, 113, 96, 127, 144]
Wj = [128, 98, 143, 97, 95, 111, 155]

# 1. Exact cost of J10_WE10 (H=15, lim=30)
t0 = time.time()
r_e10 = exact_cost(Bj, Wj + [139], 15, 30)
print(f"J10_WE10 exact_cost (lim=30) => {r_e10} [{time.time()-t0:.1f}s]", flush=True)

# 2. Exact cost of J10_WF9 (H=15, lim=30)
t0 = time.time()
r_f9 = exact_cost(Bj, Wj + [125], 15, 30)
print(f"J10_WF9  exact_cost (lim=30) => {r_f9} [{time.time()-t0:.1f}s]", flush=True)

# 3. Scan J10_WF8 and J10_WH12 (PASS-gate + Ply33-gate)
for name, wy in [("J10_WF8", 110), ("J10_WH12", 172)]:
    t0 = time.time()
    W = Wj + [wy]
    occ = set(Bj) | set(W)
    empties = [i for i in range(225) if i not in occ]
    with ThreadPoolExecutor(max_workers=7) as ex:
        res_p = list(ex.map(lambda x: (x, run_v298(Bj+[x], W, 1, 13, timeout=15)), empties))
    pass_ok = [x for x, r in res_p if r == "TRUE"]
    pass_unk = [(x, r) for x, r in res_p if r not in ("TRUE", "FALSE")]
    print(f"\n=== {name} PASS-gate(H=13) [{time.time()-t0:.1f}s]: ok={len(pass_ok)}, unk={len(pass_unk)} ===", flush=True)
    cands = pass_ok + [x for x, _ in pass_unk]
    with ThreadPoolExecutor(max_workers=7) as ex:
        res_33 = list(ex.map(lambda x: (x, run_v298(Bj+[x], W, 2, 16, timeout=25)), cands))
    p33_ok = [x for x, r in res_33 if r == "TRUE"]
    p33_unk = [(x, r) for x, r in res_33 if r not in ("TRUE", "FALSE")]
    print(f"  Ply33-gate(H=16) [{time.time()-t0:.1f}s]: ok={[c(x) for x in p33_ok]}, unk={[(c(x), r) for x, r in p33_unk]}", flush=True)
