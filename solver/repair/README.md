# Gomoku15-31 Backward-from-Exceptions Repair + Threat-Space Search

Started: 2026-12-31 19:33 UTC+8
Hard deadline: 2027-01-01 00:00 UTC+8

## Goal
Find a Black strategy for 15x15 freestyle Gomoku (Black opens H8) where EVERY line wins by ply 33 and fewer than 30 White histories per diagonal reply (96, 98, 126, 128) miss a win by ply 31.
- Solver-only findings must be clearly separated from Lean-verified proofs.
- Any candidate repair must be verified with full coverage of all legal White replies and then Lean-verified (`lake --no-cache --wfail build`, `Audit.lean`, `Tests.lean`).

## Method
1. Extract all 30 exception histories from `Gomoku/Endgame.lean` + `Gomoku/Openings/I9.lean`.
2. Build the exception branch-point tree (ply 31 down to ply 19, and earlier mainline plies 17..3).
3. Run exact cost DP & threat-space (VCF/VCT) + full-board candidate search (NOT restricted to near2!) starting from the latest branch points (smallest subtrees: ply 29, 27, 25, 23, 21, 19) and moving backward to earlier mainline/alternative branch points.
4. Confirm any hit with full legal-reply coverage and encode/verify in Lean 4.
