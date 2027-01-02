# Gomoku15-31 research notes: ply-35 relaxation and the ply-33 exception search

This directory records the local research done on top of commit `ddb251d`
("Prove a 33-ply Gomoku win and bound the 31-ply exceptions in Lean").
It keeps two kinds of result apart:

- **Lean-verified**: checked by the Lean kernel in this repository.
- **Solver-only**: produced by search programs (the Rust tools in `solver/` and the
  third-party UnknownGlyph engines). None of these has been encoded in Lean.

## Summary

| Result | Status |
|---|---|
| `Gomoku.at_most_120_exceptions`: one strategy wins by ply 31 except on at most 120 White histories (30 per diagonal reply), and `Gomoku.first_player_wins : Force 33 Turn.black empty empty` | Lean-verified (unchanged baseline) |
| `Gomoku.at_most_96_exceptions_ply35`: one strategy wins by ply 31 except on at most 96 White histories (24 per diagonal reply), and every exception wins by ply 35; `at_most_96_exceptions_ply35_bound : Force 35 .black empty empty` | Lean-verified (new in this branch) |
| A ply-33 strategy with fewer than 30 exceptions per diagonal | **Not found.** Not proved impossible either. |

The ply-35 theorem relaxes the deadline on exception lines from ply 33 to ply 35.
It does **not** improve the ply-33 result.

Verification run on 2027-01-01 (UTC+8), after deleting the build outputs of the nine changed files so they were rebuilt:

```
lake --no-cache --wfail build                 # exit 0, Build completed successfully (58 jobs)
lake env lean -DwarningAsError=true Audit.lean # exit 0, "27 project modules, 7185 theorems ... No project axioms. All theorem dependencies passed."
lake env lean -DwarningAsError=true Tests.lean # exit 0
```

The new theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
The changed files contain no `sorry`, `native_decide` or declared axioms.

## Lean changes (+422 / -2 over 9 files)

The two deleted lines are `end Gomoku.Rules` and `end Gomoku`, which were moved to the end of their files. No existing theorem was changed.

| File | +/- | Added declarations and meaning |
|---|---|---|
| `Gomoku/Quota.lean` | +21/-1 | `QuotaWith e n b w c`: the quota predicate with a parameter `e` for the extra Black stones allowed on exception lines (`e = 1` is ply 33, `e = 2` is ply 35). `QuotaWith.win`: such a quota implies `Wins (n + e)`. |
| `Gomoku/Ending.lean` | +52/-0 | `Step.keepWith`: carries a `QuotaWith` bound back across one forced main-line step. `checkWith e`: Boolean checker for endgame trees whose leaves may use `e + 1` stones. `soundWith`: the checker is sound for `QuotaWith`. |
| `Gomoku/Endgame.lean` | +73/-0 | `ending35`: the final endgame tree with two branches changed. After `W: K9` the count drops from 6 exceptions to 1, and after `W: J9` from 3 to 2. `ending35_count : Ending.count 7 ending35 = 24`. |
| `Gomoku/Openings/I9.lean` | +11/-0 | `final_quota_ply35 : QuotaWith 2 7 after18.black after18.white 24`, and `diagonal_quota_ply35 : QuotaWith 2 15 (bit 112) (bit 128) 24`, which carries it back along the diagonal main line. |
| `Gomoku/Symmetry.lean` | +33/-0 | `diagonalWith`: transports the diagonal bound to all four diagonal replies (96, 98, 126, 128) for `QuotaWith`. |
| `Gomoku/Encoding.lean` | +34/-0 | `histories_from_empty_with`: lifts `QuotaWith` from the bit encoding to board coordinates (`FewLateWith`). |
| `Gomoku/Exceptions.lean` | +148/-1 | `ByHistoryWith extraPlies` and `FewLateWith extraPlies n c`: history-level versions in which exception lines may take `extraPlies` extra plies (`extraPlies = 4` is ply 35). Plus monotonicity, the on-time embedding, the constructors `early`/`extra`/`play`, and `FewLateWith.bound`, which turns the bound into `Force (2 * k + 1 + extraPlies)`. |
| `Gomoku.lean` | +46/-0 | `opening_quota_ply35 : QuotaWith 2 16 0 0 96` (4 diagonals x 24), `at_most_96_exceptions_ply35`, and `at_most_96_exceptions_ply35_bound : Force 35 .black empty empty`. |
| `Audit.lean` | +4/-0 | `#check`/`#print axioms` for the new theorems. |

## Solver-only results (not Lean-verified)

All of the following come from search programs. Where a scan says "full board", every empty square was tried as the Black candidate. Where it says "near2", only empty squares within Chebyshev distance 2 of an existing stone were tried.

### Backward-from-exceptions repair (2026-12-31 19:33 to 2027-01-01 00:21 UTC+8)

- The 30 exception histories of the diagonal strategy all pass through the ply-19 position after Black `H11`. Costs are **per-subtree** and sum across White replies: at ply 21, the `W:F11` subtree has cost **27** and the `W:J11` subtree has cost **3**, for a total of **30** (certified in Lean by `Review.f11_cost` and `Review.j11_cost` in `tests/review/Deadline.lean`). `solver/repair/exceptions.json` lists 104 nodes of this exception tree, from ply 19 to ply 31, each carrying its local subtree exception count (not 30 per subtree).
- **Unverified search hypothesis (ply 11–31 / ply-9 cutoff)**: earlier notes in `HANDOFF.md` (2026-12-31 20:44 UTC+8) claimed that full-board scans of the main line from ply 11 through ply 31 (`after10` ... `after18`) gave a total minimum exception cost of 30 (and thus that any ply-33 reduction below 30 must branch at ply 9 or earlier):
  - Ply 19 (`after18`): `H11` was recorded as the only ply-33 winner (with local subtree winners `F9` and `H12` below it).
  - Ply 17 (`after16`): `G11` (total cost 30) and `F10` (reported `>= 30`).
  - Ply 15 (`after14`): `E7`; Ply 13 (`after12`): `G8`.
  - Ply 11 (`after10`): `J7` (total cost 30); `G7` -> `W:G8, B:H9, W:F11` -> `B:J10`, where `W:F9` was reported `>= 30`.
  - **Status**: treat the ply-9 cutoff as a **search hypothesis, not an established lower bound**. The per-scan outputs were not saved, and the pre-fix cost-DP scripts (`corridor_engine.py`, `check_j10_all4.py`, `check_a16_f10_cost.py`) could convert solver timeouts/unknowns into false `>= 30` lower bounds (see Review Fix 2 below). A complete, reproducible lower-bound check without timeout conflation has not been re-run.
- `pos12_J8` after White `J9` (a ply-15 deviation under `alternative08`): the full-board ply-33 gate eliminated 188 of 211 Black moves. Five of the 23 survivors had 209 of 210 White replies proved at ply 31. Follow-ups left `H11/H10 + B:F9` with `W:E8` and `W:I12` open at ply 33, and refuted `H11/H10 + B:I12` and `K8/L8 + B:F9` at ply 33.
- `after08 + B:H10` (ply 9; moves 7–8 `B:I11 / W:H7`, per `solver/repair/scan_ply9.py` and `solver/repair/check_j10_h10_pos12.py` — previously misattributed to `alternative08` at ply 11): 214 of 216 White replies were proved at ply 31; `W:F8` and `W:J12` were left open.

### Corridor engine (`solver/repair/corridor_engine.py`, 2026-12-31 20:38 to 2027-01-01 00:20:58 UTC+8)

Final `solver/repair/corridor_state.json`:

- 222 nodes. BLACK nodes: 18 EXPANDED, 91 PENDING, 25 DEAD (134 total). MOVE nodes: 88, all OPEN.
- Stats: expanded 18, proved0 0, solved_lt30 0, dead 25.
- Roots: `alternative08` (ply 9) EXPANDED. `after08` (ply 9), `after06` (ply 7) and `after04` (ply 5) were never expanded. `after02` was not a root.
- `alternative08` kept only `B:H9`. The other listed candidates (`J7:3, F9:3, F11:3, H11:3, E8:4, H10:4, H7:5`, where the number is the count of open White replies) were not expanded.
- The 25 DEAD leaves: 21 "v298 FALSE at ply-33", 3 "v298 FALSE at H33=17", 1 "exact endgame cost >= 30".
- DEAD results were not propagated upward: all 88 MOVE nodes are still OPEN. Two BLACK positions have every kept move ending in a DEAD child, but that only rules out the moves the engine kept.
- The 18 expansions took 12,248.5 s of wall time in total (about 3.40 h), with up to 7 workers.
- Coverage limits: Black candidates come from the near2 neighbourhood only. A move is kept only if it passes a ply-31 check, and a timeout there is not a disproof. At most 6 moves are kept per position. So this unfinished search neither finds nor rules out a ply-33 strategy with fewer than 30 exceptions.

### Enumeration campaign (`solver/campaign/driver.py`, 2026-12-30 23:40 to 2026-12-31 19:30 UTC+8)

Final `state.json` (kept locally, 3.7 MB, not in this branch): 3,874 nodes from 41 seeded roots.

| Status | Nodes |
|---|---:|
| PENDING | 1,893 |
| PRUNED | 1,062 |
| FALSE | 574 |
| TRUE | 288 |
| SPLIT | 57 |

Nodes per root (roots with more than one node):

| Root | Nodes | TRUE | FALSE | SPLIT | PRUNED | PENDING |
|---|---:|---:|---:|---:|---:|---:|
| `pos12_J8` | 1,306 | 87 | 237 | 7 | 817 | 158 |
| `alt10_H11` | 582 | 35 | 14 | 11 | 0 | 522 |
| `alt10_H10` | 545 | 63 | 157 | 13 | 59 | 253 |
| `alt10_J8` | 411 | 9 | 0 | 9 | 0 | 393 |
| `alt08_F9` | 404 | 52 | 32 | 10 | 0 | 310 |
| `after08_H10` | 367 | 40 | 49 | 4 | 186 | 88 |
| `alt10_F9` | 109 | 2 | 0 | 2 | 0 | 105 |
| `a10_leaf14` | 61 | 0 | 61 | 0 | 0 | 0 |
| `alt10_I11` | 57 | 0 | 0 | 1 | 0 | 56 |

- `pos12_J8__W_J7` became TRUE at 18:33 (UTC+8) on 2026-12-31 through `B:H11` (proved ply 33). `pos12_J8__W_J9` was still SPLIT, with 61 Black children (2 SPLIT, 37 FALSE, 22 PENDING) and no TRUE child.
- `events.jsonl` has 997 events: node_FALSE 525, node_TRUE 282, split_node 63, forced_white_split 63, propagate_FALSE 49, propagate_TRUE 6, plus 3 driver starts and 3 stops. It shows 13 gaps longer than 10 minutes, 18.1 h in total, out of a 19.83 h span, which matches the machine being suspended.
- Caveats: the driver splits nodes into near2 candidates (plus `A1` for White). A FALSE from `min_exc_v2` means no strategy below 30 exceptions was found among near2 candidates. These labels are not full-board refutations, and no campaign result is Lean-verified.
- No `CANDIDATE` file was ever written by either search.

## Timeline (UTC+8)

- 2026-12-29 22:04: upstream commit `ddb251d`.
- 2026-12-29 22:15 to 23:29: first Rust search tools written (`solver/*.rs`), with runs logged in `solver/logs/`.
- 2026-12-30 19:13: exception deadline relaxed to ply 35. `min_exc_35.rs` written at 19:40. The ply-35 result with 96 exceptions was Lean-verified and saved as `solver/backup_ply35_96.patch`, which is byte-identical to the Lean diff in this branch.
- 2026-12-30 20:08: `min_exc_v2.rs` written.
- 2026-12-30 23:31: goal set back to ply 33 with fewer than 30 exceptions per diagonal, to run until 2027-01-01 00:00.
- 2026-12-30 23:40 to 2026-12-31 19:30: enumeration campaign. Fair scheduling was added at 12:19 on 12-31.
- 2026-12-31 19:30: campaign stopped, and the work switched to backward-from-exceptions repair plus threat-space search.
- 2026-12-31 20:38 to 2027-01-01 00:20:58: corridor engine. It checks the deadline between expansions, so it stopped 21 minutes after 00:00.

## Files in this branch

- `research/README.md`: this write-up.
- `research/HANDOFF.md`: the working handoff log, copied unchanged. Some of its status lines are stale; for example, `solver/repair/STATUS.md` still says the corridor engine is running.
- `solver/*.rs`: 31 standalone Rust search tools, each compiled with `rustc -O` (rustc 1.85.1) as a check. Families:
  - `solve.rs`: bitboard base; tests the 15 `afterJ5G4*` positions for a win in k = 4.
  - `min_exc.rs`, `min_exc_v2.rs`, `min_exc_35.rs`: minimum-exception search. `min_exc_v2` takes `<label> <extra_k> <limit> <node_limit> <b_csv> <w_csv>`. `min_exc_35` adds `scan`/`move`/`sub` modes with a configurable `extra_k`.
  - `fast_exc.rs`, `vct_exc.rs`: exception search restricted to threat (VCF/VCT) moves.
  - `dfpn.rs`, `quiet_root.rs`, `sweep.rs`, `drill8.rs`, `drill8b.rs`, `drill9.rs`, `inspect_near.rs`, `alt_h7.rs`, `alt_h9.rs`, `alt_j5.rs`: df-pn searches on alternative lines.
  - `probe.rs`, `probe2.rs`, `check16.rs`, `check18.rs`, `check18_fixed.rs`, `check_h4.rs`, `check_j6_f6.rs`, `check_after16_top.rs`, `check_after18_top3.rs`, `check_a16_140.rs`, `check_a16_140_138.rs`, `check_f7_and_scan.rs`, `drill_after16_f7.rs`, `audit_after16.rs`, `audit_after18.rs`: probes and audits of candidate moves at `after16`/`after18`, screening for four-threats and fast null-move wins before a min-exception evaluation.
- `solver/campaign/`: `driver.py`, `README.md`, `STATUS.md`, `events.jsonl`.
- `solver/repair/`: 30 Python scripts (full-board scans, drills and checks of individual candidates), `corridor_engine.py`, `exceptions.json`, `corridor_state.json`, `README.md`, `STATUS.md`, and four small logs.
- The Python scripts call `../ug-ref/engine/bin/gomoku_v295_dfpn_vct`, `gomoku_v298_hyper_solver` and `solver/min_exc_v2`, and hard-code `ROOT = "/workspace/gomoku15-research"`.

## Left out on purpose

- Compiled binaries: the 31 Rust binaries (about 11-12 MB each) and the engine binaries.
- `solver/logs/` (592 files, 1.3 MB) and `solver/campaign/logs/` (957 files).
- `solver/campaign/state.json` (3.7 MB), `state.before_fair.json` (1.2 MB), `driver.before_fair.py`, lock/pid files and `__pycache__`.
- `solver/backup_ply35_96.patch`: identical to the Lean diff of this branch.
- `ug-ref/`: a checkout of the third-party repository [UnknownGlyph/gomoku15-exact-bounds](https://github.com/UnknownGlyph/gomoku15-exact-bounds) (MIT, commit `2d7ba66`), used only as an external solver.

## Still open

- Whether a ply-33 strategy with fewer than 30 exceptions per diagonal exists, in particular through a change at ply 9 or earlier: `alternative08` moves other than `H9`, `after08`, `after06`, `after04`, `after02`.
- The 91 PENDING corridor nodes, and `pos12_J8` after White `J9`.
- Any candidate would still need every legal White reply covered, distant squares included, and then a Lean proof.

## Review fixes

Fixes applied in response to the PR #1 review (review #6582685204):

1. **Immediate win priority on White's turn (`solver/campaign/driver.py`)**: `solve_node` now checks the side to move's immediate winning moves first (`winning_moves_in_one` for White before Black's `double_4` and `forced_white_reply` shortcuts on White's turn, and immediate Black five on Black's turn). Regression tests: `solver/tests/test_driver_white_win.py` (covers `H8 A1 I8 B1 J8 C1 O15 D1 K8` with White to move) and `tests/review/WhiteWins.lean`.
2. **Preserve `UNKNOWN`/`TIMEOUT` instead of false lower bounds (`solver/repair/corridor_engine.py`, `check_j10_all4.py`, `check_a16_f10_cost.py`)**: `exact_endgame_cost` / `exact_cost` now return a 3-way outcome (`"SOLVED"`, `"LOWER_BOUND"`, `"UNKNOWN"`). Unresolved Black moves are no longer treated as refuted, unresolved White replies are not counted toward the exception cutoff, and `corridor_engine.py` only marks a node `DEAD` on a proven lower bound (marking `UNKNOWN` on timeouts/unknowns). Regression tests: `solver/tests/test_corridor_engine.py` (reproduces the first `exceptions.json` position with mocked `OPEN`/`TIMEOUT`) and `tests/review/Deadline.lean`.
3. **Upward propagation and direct root alerts (`solver/repair/corridor_engine.py`)**: `CorridorEngine.propagate` now emits `CANDIDATE.json` on direct root completion and starts upward propagation at the parent of a resolved `BLACK` leaf so `SOLVED` and `DEAD` leaves update their parent `MOVE` and ancestor `BLACK` nodes. Regression tests: `solver/tests/test_corridor_engine.py`.
4. **Per-subtree vs. total costs and ply-9 cutoff status (`research/README.md`, `research/HANDOFF.md`, `solver/repair/STATUS.md`)**: clarified that subtree costs sum across branches (e.g., ply-21 `W:F11` = 27 and `W:J11` = 3, sum 30, per `Review.f11_cost` / `Review.j11_cost`) and reclassified the ply 11–31 / ply-9 cutoff claim as an unverified search hypothesis.
5. **Correct `H10` opening and ply (`research/README.md`)**: corrected the `F8`/`J12` follow-up from `alternative08` (ply 11) to `after08 + B:H10` (ply 9, moves 7–8 `I11/H7`) matching `scan_ply9.py` and `check_j10_h10_pos12.py`.

Fixes applied in response to the PR #1 second review (review #6582769228):

1. **Separate lower and upper bounds in exact cost DP and memos (`solver/repair/corridor_engine.py`, `check_j10_all4.py`, `check_a16_f10_cost.py`)**: replaced single-value `SOLVED`/`LOWER_BOUND` returns and memo entries with interval bounds `(lb, ub, move)` via `exact_endgame_bounds` / `exact_bounds`. Fallback wins when `had_unknown` is set return `UPPER_BOUND` with `(lb, ub)` rather than `SOLVED`-as-exact; parents prune only when proven lower bounds reach the cutoff and never subtract an upper bound as if minimal; memos store `(lb, ub, move)` separately so a cached upper bound is never reused as a lower bound on a tighter budget query. Regression tests: `solver/tests/test_corridor_engine.py` (nested-timeout `ply23_F11_I12`-like tree and `CacheReview` cache scenario) plus `tests/review/NestedTimeout.lean` and `tests/review/CacheReview.lean`.
2. **Order-independent propagation without premature sibling pruning (`solver/repair/corridor_engine.py`)**: `CorridorEngine.propagate` now tracks `cost` (upper bound) and `cost_lb` (proven lower bound) separately on both `MOVE` and `BLACK` nodes, only marks a `MOVE` node `DEAD` when a child is `DEAD` or the sum of proven lower bounds reaches 30, and keeps non-root sibling moves available until the combined root budget is satisfied or a sibling is dominated by its proven lower bound (`cost_lb >= best_ub`). Regression tests: `solver/tests/test_corridor_engine.py` (reviewer's 13 + {17, 1} synthetic tree in both visit orders).
3. **Separate heuristic exclusions from refutations (`solver/repair/corridor_engine.py`)**: removed the hard-coded exclusion of `I8` after `after08` (and `(I11, I8)` after `after06`) that depended on the withdrawn `after10 = 30` assumption; Step C records `incomplete_expansion = True` whenever near2 filtering, PASS-gate timeouts/open results, or shortlist truncation leave legal moves unresolved, and `propagate` marks an exhausted shortlist `UNKNOWN` rather than `DEAD`. Regression tests: `solver/tests/test_corridor_engine.py`.

### Self-review

Additional soundness fixes found and applied during self-review before the third review pass (all covered by `solver/tests/test_self_review_soundness.py`):

1. **White-turn ply-32 exception counting (`solver/campaign/driver.py`) — incorrect finding, reverted**: the change in `ba4c716` counted `225 - stones` exceptions for `double_4` at `stones == 31` and added separate `unblocked_exc` / `unblocked_ply` accounting for `forced_white_reply`. This finding was identified as incorrect and reverted. In `Gomoku/Exceptions.lean`, `ByHistory` records only the first 15 White moves, and its base case `| 1, allow, b, w => Force 1 .black b w ∨ (allow [] ∧ Force 3 .black b w)` tests an already fixed history; `at_most_120_exceptions` lists histories of length 15. A node at `stones == 31` where Black wins by ply 33 but not by ply 31 therefore counts exactly 1 exception, regardless of White's ply-32 reply. At `stones == 29`, non-blocking replies let Black win at ply 31 and cost 0.
2. **Restricted solver negative results not treated as full-board refutations (`solver/campaign/driver.py`)**: `min_exc_v2` searches only `near2` moves, and `v295_dfpn_vct` uses threat/Top-K move generation at OR nodes; their negative results (`None (ab=false)` and `DISPROVED`/`BOUNDED_FAIL`/`dn=0`) are no longer marked `FALSE` and now fall through to full-board `v298_t1` or `SPLIT`.
3. **Exhaustive White splits, incomplete Black splits, and candidate gating (`solver/campaign/driver.py`)**: `_split_node` and `_expand_remaining_white_replies` on White's turn (`turn == 2`) now expand all `225 - stones` legal empty squares rather than `near2 + A1` before setting `all_white_expanded = True`; Black `near2` splits record `incomplete_expansion = True` and resolve to `UNKNOWN` rather than `FALSE` if all shortlisted children are `FALSE`; `_handle_root_true` no longer flags `CANDIDATE` when `exc_count is None`.
4. **No fabricated lower bounds from upper bounds or legacy state (`solver/repair/corridor_engine.py`)**: removed the `note`-string heuristic in `propagate` that overwrote `cost_lb = 0` with `cost`, and removed the `_node_lb` fallback that treated `cost` as `cost_lb` when resuming legacy `corridor_state.json` entries lacking `cost_lb`.
5. **Pruning through `SOLVED` intermediate nodes and `PRUNED` guard in propagation (`solver/repair/corridor_engine.py`)**: `prune_subtree` now recurses through `SOLVED` nodes so `PENDING` descendants under a `DEAD`/`PRUNED` ancestor are pruned, `prune_dominated_children` also prunes dominated `SOLVED` siblings' pending descendants, and `propagate` stops at `PRUNED` nodes instead of overwriting their status.
6. **Interval bounds in `check_new_cands.py` (`solver/repair/check_new_cands.py`)**: replaced the remaining pre-review `exact_cost` copy with delegation to `corridor_engine.exact_endgame_bounds` / `exact_endgame_cost` so timeouts and unknowns are preserved as `UNKNOWN` instead of `>= limit`.
7. **Defensive five-in-a-row check before calling `v298` (`corridor_engine.py`, `check_j10_all4.py`, `check_a16_f10_cost.py`)**: `v298_hyper_solver` assumes neither side already has a five-in-a-row on the input board and returns `answer=TRUE` even when White already has five; `exact_endgame_bounds` / `exact_bounds` now check `has_five(W)` and `has_five(B)` at entry (and validate odd `H >= 1`). Also added a property test over 60 random 2-ply/4-ply synthetic game trees comparing `exact_endgame_bounds` against a brute-force reference DP under random timeouts and shared multi-limit memos.

8. **Terminal five-in-a-row precedence and immediate Black win-in-1 (`driver.py`, `corridor_engine.py`, `check_j10_all4.py`, `check_a16_f10_cost.py`)**: aligned terminal checks with `Gomoku/Rules.lean:48-50` and `Gomoku/Exceptions.lean:23` (`¬ Five w ∧ (Five b ∨ ...)`) so `has_five(W)` always takes precedence over `has_five(B)`; added an immediate win-in-1 (`has_five(B + [x])`) fast path in `exact_endgame_bounds` / `exact_bounds` because `v298_hyper_solver` returns `answer=FALSE` on `turn=2` when Black already has five on the input board; added `has_five(W)` / `has_five(B)` entry guards to `CorridorEngine.process_node` so White-five boards at `ply <= 17` become `DEAD` instead of `UNKNOWN`; updated `CorridorEngine.prune_other_children` to also recurse through already-`SOLVED` sibling `MOVE` nodes so their `PENDING` descendants are pruned.

## Known limitations

- Historical logs and state snapshots committed in this branch (`solver/campaign/events.jsonl`, `solver/repair/corridor_state.json`, `solver/repair/STATUS.md`, `research/HANDOFF.md`) were generated before the Round 1, Round 2, and Self-review fixes and were not re-run.
- In `solver/campaign/driver.py`, `seed_campaign()` seeds `pos12_J8` with `all_white_expanded = True` based on an earlier Round 4 `near2` check (59/61 replies); any real candidate from `pos12_J8` would still require full-board verification of all 212 legal White replies and Lean encoding.
- The other ad-hoc exploratory scripts in `solver/repair/` (`scan_*.py`, `drill_*.py`, `probe_frontiers.py`, `full_board_dp.py`, etc.) and the standalone Rust binaries in `solver/*.rs` are diagnostic search tools, not proof or refutation certificates. Only the Lean theorems checked by `lake build` and `Audit.lean` are verified proofs.
- `gomoku_v295_dfpn_vct` is sound for `PROVED` (`pn == 0`), but uses restricted OR-node move generation, so its `DISPROVED`/`BOUNDED_FAIL` (`dn == 0`) is not a full-board refutation. `gomoku_v298_hyper_solver` assumes neither side already has a five-in-a-row on the input board.
