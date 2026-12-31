#!/usr/bin/env python3
import subprocess, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def run_v298(B, W, t, h, maxnodes=25000000, timeout=25):
    p = subprocess.run([V298,"--bset",",".join(map(c,B)),"--wset",",".join(map(c,W)),"--turn",str(t),"--horizon",str(h),"--tt-bits","18","--maxnodes",str(maxnodes)], capture_output=True, text=True, timeout=timeout)
    if "answer=TRUE" in p.stdout: return "TRUE"
    if "answer=FALSE" in p.stdout: return "FALSE"
    return "UNK"

memo = {}

def exact_cost(B, W, H, limit, depth=0):
    if limit <= 0:
        return None
    key = (frozenset(B), frozenset(W), H)
    if key in memo:
        val = memo[key]
        if val is None or val[0] >= limit:
            return None
        return val
    if run_v298(B, W, 1, H) == "TRUE":
        memo[key] = (0, None)
        return (0, None)
    if limit == 1:
        return None
    if H == 1:
        if run_v298(B, W, 1, 3) == "TRUE":
            memo[key] = (1, "LAST")
            return (1, "LAST")
        return None
    occ = set(B) | set(W)
    empties = [i for i in range(225) if i not in occ]
    with ThreadPoolExecutor(max_workers=7) as ex:
        pass_ok = [x for x, r in zip(empties, ex.map(lambda x: run_v298(B+[x], W, 1, H-2), empties)) if r != "FALSE"]
    with ThreadPoolExecutor(max_workers=7) as ex:
        p33_ok = [x for x, r in zip(pass_ok, ex.map(lambda x: run_v298(B+[x], W, 2, H+1), pass_ok)) if r == "TRUE"]
    if depth == 0:
        print(f"  depth=0 H={H} pass_ok={len(pass_ok)} p33_ok={[c(x) for x in p33_ok]}", flush=True)
    best = None
    for x in p33_ok:
        rem = [y for y in empties if y != x]
        with ThreadPoolExecutor(max_workers=7) as ex:
            fail_ys = [y for y, r in zip(rem, ex.map(lambda y: run_v298(B+[x], W+[y], 1, H-2), rem)) if r != "TRUE"]
        if depth <= 1:
            print(f"    {'  '*depth}B:{c(x)} -> fail_ys({len(fail_ys)})={[c(y) for y in fail_ys[:15]]}", flush=True)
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
            if depth == 0:
                print(f"  >>> NEW BEST at depth=0: cost={total} via B:{c(x)}", flush=True)
            if limit == 0:
                break
    if best is not None:
        memo[key] = best
    return best

B0 = [112,126,141,158,113,99,111,94,140]
W0 = [128,98,143,97,95,127,96,110,156]

print("=== Testing a16_F10_WG11 + B:J8(114) + W:K8(115) (H=11, lim=30) ===", flush=True)
t0 = time.time()
r1 = exact_cost(B0 + [114], W0 + [115], 11, 30)
print(f"RESULT B:J8/W:K8 => {r1} ({time.time()-t0:.1f}s)", flush=True)

print("=== Testing a16_F10_WG11 + B:D10(138) + W:E10(139) (H=11, lim=30) ===", flush=True)
t0 = time.time()
r2a = exact_cost(B0 + [138], W0 + [139], 11, 30)
print(f"RESULT B:D10/W:E10 => {r2a} ({time.time()-t0:.1f}s)", flush=True)
if r2a is not None and r2a[0] < 30:
    print(f"=== Testing a16_F10_WG11 + B:D10(138) + W:H10(142) (H=11, lim={30-r2a[0]}) ===", flush=True)
    t0 = time.time()
    r2b = exact_cost(B0 + [138], W0 + [142], 11, 30 - r2a[0])
    print(f"RESULT B:D10/W:H10 => {r2b} ({time.time()-t0:.1f}s)", flush=True)
