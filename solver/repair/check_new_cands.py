#!/usr/bin/env python3
import json, os, sys

ROOT = "/workspace/gomoku15-research"
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from corridor_engine import exact_endgame_bounds, exact_endgame_cost


def idx_to_coord(i):
    return chr(65 + (i % 15)) + str((i // 15) + 1)


def coord_to_idx(s):
    return (int(s[1:]) - 1) * 15 + (ord(s[0]) - 65)


def exact_cost(B, W, H, limit, memo=None):
    """Delegate to interval-bound exact_endgame_cost so timeouts/UNK never become false lower bounds."""
    return exact_endgame_cost(B, W, H, limit, memo=memo)


def check_candidate(B, W, H, fail_ws, curr_exc, memo=None):
    """Evaluate a candidate Black move over fail_ws using separate proven lower and upper bounds."""
    if memo is None:
        memo = {}
    total_lb = 0
    total_ub = 0
    details = []
    refuted = False
    for idx, wc in enumerate(fail_ws):
        rem_after = len(fail_ws) - 1 - idx
        sub_limit = curr_exc - total_lb - rem_after
        if sub_limit <= 0:
            refuted = True
            details.append(f"W:{wc}(pruned lb>={curr_exc})")
            break
        lb, ub, mv = exact_endgame_bounds(B, W + [coord_to_idx(wc)], H - 2, sub_limit, memo=memo)
        total_lb += lb
        if total_lb + rem_after >= curr_exc:
            refuted = True
            details.append(f"W:{wc}>={lb}")
            break
        if ub is None:
            total_ub = None
            details.append(f"W:{wc}=UNKNOWN(lb={lb})")
        else:
            if total_ub is not None:
                total_ub += ub
            if lb == ub:
                details.append(f"W:{wc}={ub}(B:{mv})")
            else:
                details.append(f"W:{wc} in [{lb},{ub}](B:{mv})")
    if refuted or total_lb >= curr_exc:
        return ("LOWER_BOUND", total_lb, None, details)
    if total_ub is not None and total_ub < curr_exc:
        status = "SOLVED" if total_lb == total_ub else "UPPER_BOUND"
        return (status, total_lb, total_ub, details)
    return ("UNKNOWN", total_lb, total_ub, details)


if __name__ == "__main__":
    with open(f"{ROOT}/solver/repair/exceptions.json") as f:
        bps = {bp["pathKey"]: bp for bp in json.load(f)}

    tests = [
        ("ply25_F11_I12_J9", "E8", ["D7"], 3),
        ("ply25_F11_I12_J11", "E8", ["D7"], 6),
        ("ply25_F11_I12_K9", "E8", ["D7"], 6),
        ("ply21_J11", "F10", ["E11", "K12"], 3),
        ("ply21_J11", "E11", ["F11"], 3),
    ]

    memo = {}
    for key, b_coord, fail_ws, curr_exc in tests:
        bp = bps[key]
        B = bp["blackMoves"] + [coord_to_idx(b_coord)]
        W = bp["whiteMoves"]
        H = bp["horizon31"]
        status, lb, ub, details = check_candidate(B, W, H, fail_ws, curr_exc, memo=memo)
        print(f"{key} + B:{b_coord} (curr_exc={curr_exc}) => {status} lb={lb} ub={ub} {details}")
