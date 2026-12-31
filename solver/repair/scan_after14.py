#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def idx_to_coord(i):
    return chr(65 + (i % 15)) + str((i // 15) + 1)

def run_v298(b_list, w_list, turn, horizon, maxnodes=20_000_000, timeout=8):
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

# after14: 7 B stones, 7 W stones, ply 15, H=17 (ply 31), PASS-gate H-2=15
B = [112, 126, 141, 158, 113, 99, 111]
W = [128, 98, 143, 97, 95, 127, 96]
H = 17
occ = set(B) | set(W)
empties = [i for i in range(225) if i not in occ]

t0 = time.time()
print(f"Scanning after14 (ply 15, H={H}, PASS-gate H-2={H-2}) across ALL {len(empties)} empty squares...", flush=True)

pass_ok = []
pass_false = []
pass_unk = []
def check_pass(x):
    ans, out = run_v298(B + [x], W, 1, H - 2, maxnodes=15_000_000, timeout=8)
    return x, ans, out

with ThreadPoolExecutor(max_workers=7) as ex:
    for x, ans, out in ex.map(check_pass, empties):
        if ans == "TRUE":
            pass_ok.append(x)
        elif ans == "FALSE":
            pass_false.append(x)
        else:
            pass_unk.append((x, ans))

print(f"PASS-gate done in {time.time()-t0:.1f}s: true={len(pass_ok)}, false={len(pass_false)}, unk={len(pass_unk)}", flush=True)
print("  pass_ok:", [f"{idx_to_coord(x)}({x})" for x in pass_ok], flush=True)
if pass_unk:
    print("  pass_unk:", [(idx_to_coord(x), a) for x, a in pass_unk], flush=True)

# Now check ply-33 legality (turn=2, horizon=H+1=18) for pass_ok + pass_unk!
cands = pass_ok + [x for x, _ in pass_unk]
def check_ply33(x):
    ans, out = run_v298(B + [x], W, 2, H + 1, maxnodes=25_000_000, timeout=20)
    return x, ans, out

p33_ok = []
p33_false = []
p33_unk = []
with ThreadPoolExecutor(max_workers=7) as ex:
    for x, ans, out in ex.map(check_ply33, cands):
        if ans == "TRUE":
            p33_ok.append(x)
        elif ans == "FALSE":
            p33_false.append(x)
        else:
            p33_unk.append((x, ans))

print(f"Ply-33 gate done in {time.time()-t0:.1f}s: true={len(p33_ok)}, false={len(p33_false)}, unk={len(p33_unk)}", flush=True)
print("  p33_ok:", [f"{idx_to_coord(x)}({x})" for x in p33_ok], flush=True)
if p33_unk:
    print("  p33_unk:", [(idx_to_coord(x), a) for x, a in p33_unk], flush=True)
