#!/usr/bin/env python3
import json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

with open(f"{ROOT}/solver/repair/exceptions.json") as f:
    bps = json.load(f)

# Filter to ply <= 29 (ply 31 is trivial 1-move check)
targets = [bp for bp in bps if bp["ply"] <= 29]
targets.sort(key=lambda x: (-x["ply"], -x["excCount"]))

def run_one(bp):
    h = bp["horizon31"]
    maxnodes = 50_000_000 if h >= 9 else 20_000_000
    timeout = 60 if h >= 9 else 30
    cmd = [V298, "--bset", bp["bCoords"], "--wset", bp["wCoords"], "--turn", "1", "--horizon", str(h), "--tt-bits", "19", "--maxnodes", str(maxnodes)]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out = p.stdout.strip()
        return bp, out
    except subprocess.TimeoutExpired:
        return bp, f"TIMEOUT({timeout}s)"

results = []
with ThreadPoolExecutor(max_workers=7) as ex:
    futs = [ex.submit(run_one, bp) for bp in targets]
    for fut in as_completed(futs):
        bp, out = fut.result()
        results.append((bp["ply"], bp["excCount"], bp["pathKey"], bp["horizon31"], out))

results.sort(key=lambda x: (-x[0], -x[1], x[2]))
for ply, exc, key, h, out in results:
    # Only print full line for ply <= 25 or any non-FALSE
    if ply <= 25 or "answer=FALSE" not in out:
        print(f"ply={ply:2d} h={h:2d} exc={exc:2d} {key:28s} => {out}")

# Summary by ply
from collections import Counter
for ply in sorted(set(r[0] for r in results), reverse=True):
    sub = [r for r in results if r[0] == ply]
    cnt = Counter("TRUE" if "answer=TRUE" in r[4] else ("FALSE" if "answer=FALSE" in r[4] else "OTHER") for r in sub)
    print(f"SUMMARY ply={ply:2d}: total={len(sub)} {dict(cnt)}")
