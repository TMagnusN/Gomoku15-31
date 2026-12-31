#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"

def idx_to_coord(i):
    return chr(65 + (i % 15)) + str((i // 15) + 1)

def run_v298(b_list, w_list, turn, horizon, maxnodes=15_000_000, timeout=6):
    b_str = ",".join(idx_to_coord(i) for i in b_list)
    w_str = ",".join(idx_to_coord(i) for i in w_list)
    cmd = [V298, "--bset", b_str, "--wset", w_str, "--turn", str(turn), "--horizon", str(horizon), "--tt-bits", "19", "--maxnodes", str(maxnodes)]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out = p.stdout.strip()
        if "answer=TRUE" in out: return "TRUE", out
        if "answer=FALSE" in out: return "FALSE", out
        return "UNKNOWN", out
    except subprocess.TimeoutExpired:
        return "TIMEOUT", f"TIMEOUT({timeout}s)"

# First test after10 + B:G7(96) with v295 (ply 31: rem_ply=20, ply 33: rem_ply=22) and v298 (turn=2, H=22, 30s)
B10 = [112, 126, 141, 158, 113, 96]
W10 = [128, 98, 143, 97, 95]
print("=== Testing after10 + B:G7(96) ===", flush=True)
ans298, out298 = run_v298(B10, W10, 2, 22, maxnodes=60_000_000, timeout=30)
print(f"  v298 (ply33, H=22): {ans298} | {out298}", flush=True)

# Check v295 on after10 + B:G7(96) for ply 31 (rem-ply=20)
b_str = ",".join(idx_to_coord(i) for i in B10)
w_str = ",".join(idx_to_coord(i) for i in W10)
p = subprocess.run([V295, "--attacker", "1", "--bset", b_str, "--wset", w_str, "--turn", "2", "--rem-ply", "20", "--tt-bits", "20", "--max-sec", "20"], capture_output=True, text=True, timeout=30)
print(f"  v295 (ply31, rem=20): {p.stdout.strip().splitlines()[-3:] if p.stdout.strip() else p.stderr.strip()}", flush=True)

# Now scan after08 (ply 9, H=23, ply-33 gate turn=2 H=24) and alternative08 (ply 9, H=23, ply-33 gate turn=2 H=24)
positions = [
    ("after08", [112, 126, 141, 158], [128, 98, 143, 97], 23),
    ("alternative08", [112, 126, 141, 113], [128, 98, 143, 111], 23),
]

for name, B, W, H in positions:
    occ = set(B) | set(W)
    empties = [i for i in range(225) if i not in occ]
    t0 = time.time()
    print(f"\n=== Scanning {name} (ply 9, H={H}) ply-33 gate (turn=2, H={H+1}) across ALL {len(empties)} squares ===", flush=True)
    p33_true, p33_false, p33_unk = [], [], []
    with ThreadPoolExecutor(max_workers=7) as ex:
        for x, (ans, out) in zip(empties, ex.map(lambda x: run_v298(B + [x], W, 2, H + 1, maxnodes=10_000_000, timeout=4), empties)):
            if ans == "TRUE": p33_true.append(x)
            elif ans == "FALSE": p33_false.append(x)
            else: p33_unk.append((x, ans))
    print(f"{name} done in {time.time()-t0:.1f}s: true={len(p33_true)}, false={len(p33_false)}, unk={len(p33_unk)}", flush=True)
    print("  true:", [f"{idx_to_coord(x)}({x})" for x in p33_true], flush=True)
    print("  unk:", [f"{idx_to_coord(x)}({x})" for x, _ in p33_unk], flush=True)
