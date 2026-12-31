#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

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

def run_v298(B, W, turn, h, sec=15):
    cmd = [V298, "--bset", ",".join(map(c, B)), "--wset", ",".join(map(c, W)),
           "--turn", str(turn), "--horizon", str(h), "--tt-bits", "19", "--maxnodes", "30000000"]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec)
        out = p.stdout.strip()
        if "answer=TRUE" in out: return "TRUE", out
        if "answer=FALSE" in out: return "FALSE", out
        return "UNK", out
    except subprocess.TimeoutExpired:
        return "TIMEOUT", f"TIMEOUT({sec}s)"

# 1. Check White replies of after10+G7/G8+H9/F11 + B:J10(144)
print("=== 1. White replies of after10+G7/G8+H9/F11 + B:J10(144) (v295 p31 rem=15, sec=1) ===", flush=True)
Bj10 = [112, 126, 141, 158, 113, 96, 127, 144]
Wj10 = [128, 98, 143, 97, 95, 111, 155]
occ = set(Bj10) | set(Wj10)
empties = [i for i in range(225) if i not in occ]
open_ys = []
with ThreadPoolExecutor(max_workers=7) as ex:
    for y, (st, line) in zip(empties, ex.map(lambda y: run_v295(Bj10, Wj10 + [y], 1, 15, sec=1), empties)):
        if st != "PROVED":
            open_ys.append((y, st, line))
print(f"  Non-proved ({len(open_ys)}):", [(c(y), st) for y, st, _ in open_ys[:15]], flush=True)
# Test those open_ys at ply-33 (H=17) with v298!
if open_ys:
    with ThreadPoolExecutor(max_workers=7) as ex:
        for (y, _, _), (ans, out) in zip(open_ys[:14], ex.map(lambda t: run_v298(Bj10, Wj10 + [t[0]], 1, 17, sec=20), open_ys[:14])):
            print(f"  J10 + W:{c(y)}({y}) [p33 H=17]: {ans} | {out[:100]}", flush=True)

# 2. PASS-gate (turn=1, H=15, ply 31) on all 23 pos12_J8__W_J9 candidates!
print("\n=== 2. PASS-gate (turn=1, H=15, ply 31) on 23 pos12_J8__W_J9 candidates ===", flush=True)
Bp = [112, 126, 141, 113, 127, 97, 114]
Wp = [128, 98, 143, 111, 155, 82, 129]
cands = [53, 67, 69, 70, 83, 85, 99, 100, 115, 116, 123, 130, 131, 139, 140, 147, 154, 156, 157, 158, 171, 185, 187]
pass_true, pass_false, pass_unk = [], [], []
with ThreadPoolExecutor(max_workers=7) as ex:
    for x, (ans, out) in zip(cands, ex.map(lambda x: run_v298(Bp + [x], Wp, 1, 15, sec=10), cands)):
        if ans == "TRUE": pass_true.append(x)
        elif ans == "FALSE": pass_false.append(x)
        else: pass_unk.append((x, ans))
print(f"  PASS-gate: TRUE={len(pass_true)}, FALSE={len(pass_false)}, UNK/TO={len(pass_unk)}", flush=True)
print("  TRUE:", [f"{c(x)}({x})" for x in pass_true], flush=True)
if pass_unk:
    print("  UNK/TO:", [(c(x), a) for x, a in pass_unk], flush=True)

# For every PASS-gate TRUE move in pos12_J8__W_J9, check how many White replies fail ply-31 (rem=15, sec=1)!
for x in pass_true:
    B = Bp + [x]
    occ2 = set(B) | set(Wp)
    emp2 = [i for i in range(225) if i not in occ2]
    non_p = []
    with ThreadPoolExecutor(max_workers=7) as ex:
        for y, (st, line) in zip(emp2, ex.map(lambda y: run_v295(B, Wp + [y], 1, 15, sec=1), emp2)):
            if st != "PROVED":
                non_p.append((y, st))
    print(f"  pos12_J8__W_J9 + B:{c(x)}({x}): {len(emp2)-len(non_p)}/{len(emp2)} W replies PROVED p31; open({len(non_p)})={[c(y) for y, _ in non_p[:15]]}", flush=True)
