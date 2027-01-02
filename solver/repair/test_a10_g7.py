#!/usr/bin/env python3
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = "/workspace/gomoku15-research"
V295 = f"{ROOT}/ug-ref/engine/bin/gomoku_v295_dfpn_vct"
V298 = f"{ROOT}/ug-ref/engine/bin/gomoku_v298_hyper_solver"

def c(i): return chr(65+(i%15))+str((i//15)+1)

B = [112, 126, 141, 158, 113, 96]
W = [128, 98, 143, 97, 95]
b_str = ",".join(map(c, B))
w_str = ",".join(map(c, W))

# 1. Run v295 on after10 + B:G7(96) at rem_ply=20 (ply 31, 0 exc) for 120s and rem_ply=22 (ply 33) for 60s in parallel!
def run_root(rem, sec, dump):
    cmd = [V295, "--attacker", "1", "--bset", b_str, "--wset", w_str, "--turn", "2", "--rem-ply", str(rem), "--tt-bits", "21", "--max-sec", str(sec), "--dump", dump]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=sec+30)
    return rem, p.stdout.strip(), p.stderr.strip()

print("Running v295 on after10+B:G7(96) for rem_ply=20 (ply31) and rem_ply=22 (ply33)...", flush=True)
with ThreadPoolExecutor(max_workers=2) as ex:
    f20 = ex.submit(run_root, 20, 120, f"{ROOT}/solver/repair/a10_g7_p31.json")
    f22 = ex.submit(run_root, 22, 90, f"{ROOT}/solver/repair/a10_g7_p33.json")
    for f in [f22, f20]:
        rem, out, err = f.result()
        print(f"=== v295 rem_ply={rem} ===", flush=True)
        print(out[-800:], flush=True)
        if err: print("ERR:", err[-300:], flush=True)
