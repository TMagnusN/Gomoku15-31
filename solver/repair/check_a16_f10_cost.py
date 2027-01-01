#!/usr/bin/env python3
import subprocess, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

def run_v298(B, W, t, h, maxnodes=25000000, timeout=25):
    try:
        p = subprocess.run([V298,"--bset",",".join(map(c,B)),"--wset",",".join(map(c,W)),"--turn",str(t),"--horizon",str(h),"--tt-bits","18","--maxnodes",str(maxnodes)], capture_output=True, text=True, timeout=timeout)
        if "answer=TRUE" in p.stdout: return "TRUE"
        if "answer=FALSE" in p.stdout: return "FALSE"
        return "UNK"
    except subprocess.TimeoutExpired:
        return "TIMEOUT"

memo = {}

def exact_cost(B, W, H, limit, depth=0):
    """Exact full-board cost DP returning ("SOLVED", cost, move) | ("LOWER_BOUND", None, None) | ("UNKNOWN", None, None)."""
    if limit <= 0:
        return ("LOWER_BOUND", None, None)
    key = (frozenset(B), frozenset(W), H)
    if key in memo:
        kind, val = memo[key]
        if kind == "SOLVED":
            return ("SOLVED", val[0], val[1]) if val[0] < limit else ("LOWER_BOUND", None, None)
        if kind == "LOWER_BOUND" and val >= limit:
            return ("LOWER_BOUND", None, None)
    ans = run_v298(B, W, 1, H)
    if ans == "TRUE":
        memo[key] = ("SOLVED", (0, None))
        return ("SOLVED", 0, None)
    if limit == 1:
        if ans == "FALSE":
            prev_lb = memo[key][1] if (key in memo and memo[key][0] == "LOWER_BOUND") else 0
            memo[key] = ("LOWER_BOUND", max(prev_lb, 1))
            return ("LOWER_BOUND", None, None)
        return ("UNKNOWN", None, None)
    if H == 1:
        a3 = run_v298(B, W, 1, 3)
        if a3 == "TRUE":
            memo[key] = ("SOLVED", (1, "LAST"))
            return ("SOLVED", 1, "LAST")
        if a3 == "FALSE":
            return ("LOWER_BOUND", None, None)
        return ("UNKNOWN", None, None)
    had_unknown = (ans != "FALSE")
    occ = set(B) | set(W)
    empties = [i for i in range(225) if i not in occ]
    with ThreadPoolExecutor(max_workers=7) as ex:
        pass_res = list(ex.map(lambda x: run_v298(B+[x], W, 1, H-2), empties))
    pass_ok = [x for x, r in zip(empties, pass_res) if not (r == "FALSE" and limit <= len(empties) - 1)]
    with ThreadPoolExecutor(max_workers=7) as ex:
        p33_res = list(ex.map(lambda x: run_v298(B+[x], W, 2, H+1), pass_ok))
    p33_ok = []
    for x, r in zip(pass_ok, p33_res):
        if r == "TRUE":
            p33_ok.append(x)
        elif r != "FALSE":
            had_unknown = True
    if depth == 0:
        print(f"  depth=0 H={H} pass_ok={len(pass_ok)} p33_ok={[c(x) for x in p33_ok]} had_unknown={had_unknown}", flush=True)
    best = None
    orig_limit = limit
    for x in p33_ok:
        rem = [y for y in empties if y != x]
        with ThreadPoolExecutor(max_workers=7) as ex:
            y_res = list(ex.map(lambda y: run_v298(B+[x], W+[y], 1, H-2), rem))
        refuted_ys = [y for y, r in zip(rem, y_res) if r == "FALSE"]
        unknown_ys = [y for y, r in zip(rem, y_res) if r not in ("TRUE", "FALSE")]
        if depth <= 1:
            print(f"    {'  '*depth}B:{c(x)} -> refuted_ys({len(refuted_ys)})={[c(y) for y in refuted_ys[:15]]} unknown_ys({len(unknown_ys)})", flush=True)
        if len(refuted_ys) >= limit:
            continue
        if unknown_ys:
            had_unknown = True
            continue
        total = 0
        ok = True
        for y in refuted_ys:
            sub_st, sub_cost, _ = exact_cost(B+[x], W+[y], H-2, limit - total, depth+1)
            if sub_st == "SOLVED":
                total += sub_cost
                if total >= limit:
                    ok = False
                    break
            elif sub_st == "LOWER_BOUND":
                ok = False
                break
            else:
                had_unknown = True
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
        memo[key] = ("SOLVED", best)
        return ("SOLVED", best[0], best[1])
    if had_unknown:
        return ("UNKNOWN", None, None)
    prev_lb = memo[key][1] if (key in memo and memo[key][0] == "LOWER_BOUND") else 0
    memo[key] = ("LOWER_BOUND", max(prev_lb, orig_limit))
    return ("LOWER_BOUND", None, None)


if __name__ == "__main__":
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
    if r2a[0] == "SOLVED" and r2a[1] < 30:
        print(f"=== Testing a16_F10_WG11 + B:D10(138) + W:H10(142) (H=11, lim={30-r2a[1]}) ===", flush=True)
        t0 = time.time()
        r2b = exact_cost(B0 + [138], W0 + [142], 11, 30 - r2a[1])
        print(f"RESULT B:D10/W:H10 => {r2b} ({time.time()-t0:.1f}s)", flush=True)
