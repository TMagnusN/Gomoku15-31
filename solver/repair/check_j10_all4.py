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
            memo[key] = ("LOWER_BOUND", max(memo.get(key, ("LOWER_BOUND", 0))[1] if memo.get(key, (None,))[0] == "LOWER_BOUND" else 0, 1))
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
        pass_res = list(ex.map(lambda x: run_v298(B+[x], W, 1, H-2, timeout=12), empties))
    pass_ok = [x for x, r in zip(empties, pass_res) if not (r == "FALSE" and limit <= len(empties) - 1)]
    with ThreadPoolExecutor(max_workers=7) as ex:
        p33_res = list(ex.map(lambda x: run_v298(B+[x], W, 2, H+1, timeout=20), pass_ok))
    p33_ok = []
    for x, r in zip(pass_ok, p33_res):
        if r == "TRUE":
            p33_ok.append(x)
        elif r != "FALSE":
            had_unknown = True
    best = None
    orig_limit = limit
    for x in p33_ok:
        rem = [y for y in empties if y != x]
        with ThreadPoolExecutor(max_workers=7) as ex:
            y_res = list(ex.map(lambda y: run_v298(B+[x], W+[y], 1, H-2, timeout=12), rem))
        refuted_ys = [y for y, r in zip(rem, y_res) if r == "FALSE"]
        unknown_ys = [y for y, r in zip(rem, y_res) if r not in ("TRUE", "FALSE")]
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
        print(f"  Ply33-gate(H=16): TRUE={len(p33_ok)} {[c(x) for x in p33_ok]}, UNK={len(p33_unk)} {[(c(x),r) for x,r in p33_unk]}", flush=True)
