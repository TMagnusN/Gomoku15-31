# Gomoku15-31 Exception Reduction Handoff

Last updated: 2026-12-30 23:40 (UTC+8)

## Active Standing Order (Ply-33 Rule — Continuous Campaign until 2027-01-01 00:00 UTC+8)
- **Goal**: Fewer than **30** exceptions per diagonal (ideally **0**) under the original **ply-33** rule (`extra_k = 1`, every line wins by ply 33).
- **Ply-35 work dropped**; Lean-verified ply-35 backup preserved at `solver/backup_ply35_96.patch`.
- **Persistent Campaign**: `/workspace/gomoku15-research/solver/campaign/`
  - Driver: `solver/campaign/driver.py` (detached, 7 workers, `--tt-bits 20`, auto-stops at `2027-01-01 00:00:00 UTC+8`).
  - Supervisor handbook: `solver/campaign/README.md`.
  - Live status: `solver/campaign/STATUS.md`, event log: `solver/campaign/events.jsonl`, candidate alert: `solver/campaign/CANDIDATE`.

## Seeded Priority Queue (41 Roots, 44 Initial Nodes)
1. **Prio 10 — `pos12 + B: J8(114)`**: 59/61 White replies already ply-31 `TRUE` in Round 4; only `W: J7(99)` and `W: J9(129)` open.
2. **Prio 20 — `alt10 + B: H10(142)`**: 3/4 blocking White replies (`H7, H12, H6`) already ply-31 `TRUE` in Round 4; `W: H11(157)` open (auto-expands all remaining White replies if `H11` wins).
3. **Prio 30 — Other `alt10` ply-11 moves**: `H11, J8, F9, I11, J7, G11, F10, J9, E9, H6`.
4. **Prio 39–40 — `a10_leaf14`**: `B: F9(125)` (Round 4 `pn=80` survivor) + root `a10_leaf14`.
5. **Prio 50 — Other `after10` deviations**: `H9, G8, G11, H10, F11, J8, F9, H11, E8, F10`.
6. **Prio 60 — Other `alternative08` deviations**: `H7, H10, J7, I11, F9, G11, J8, H11, F11`.
7. **Prio 70 — Other `after08` deviations**: `H9, G8, H10, F9, J7, G11, H11, F10`.

## Historical Baseline
- Original Lean-verified ply-33 baseline: `Gomoku.at_most_120_exceptions` (**30** exceptions/diagonal, **120** total).
- Mainline `after12`–`after18` under ply 33 was previously closed in Rounds 1–3 (solver-only `near2` scans).
- Archived ply-35 96-exception Lean patch preserved at `solver/backup_ply35_96.patch`.

## Supervisor log
- 2026-12-31 00:27 UTC+8: driver PID 615774 alive, 7/7 workers. Event gap 23:53–00:25 traced to box suspension (process monotonic elapsed < wall-clock elapsed); progress resumed on its own, no restart needed. Nodes: 651 total (TRUE 7 / FALSE 20 / SPLIT 17 / RUNNING 7 / PENDING 600). pos12_J8 still open on W:J7 and W:J9 (B:J9 vs W:J7 split: 7 TRUE, 55 pending). No CANDIDATE yet. All results are solver-only, not Lean-verified.
- 2026-12-31 03:25 UTC+8: driver PID 615774 alive, 7/7 workers, solver child processes all < 7 min elapsed (budgets enforced). Second event gap 00:34–03:22 matches another box suspension (driver lstart shows 02:59 after resume); no restart needed. Nodes: 844 total (TRUE 15 / FALSE 44 / SPLIT 19 / RUNNING 7 / PENDING 759). FALSE breakdown: 28 White-node v298 complete FALSE, 6 Black-node v295 TIMEOUT + v298 FALSE, 2 v295 BOUNDED_FAIL, 8 propagated. pos12_J8: W:J7 split (11 FALSE / 45 pending / 3 split / 2 running), W:J9 split (12 FALSE / 47 pending / 2 split); B:J9 vs W:J7 has 11 TRUE, 50 pending; W:K10 under it just split into 66. Queue ample, no new work added. No CANDIDATE. All results solver-only, not Lean-verified.
- 2026-12-31 06:24 UTC+8: driver PID 615774 alive, 7/7 workers, events resumed at 06:2x after another box-suspension gap (03:26–~06:20; process elapsed << wall-clock). No restart needed. pos12_J8 subtree: TRUE 22 / FALSE 57 / SPLIT 15 / RUNNING 7 / PENDING 489 (global 908 nodes). W:J7 and W:J9 still open. No CANDIDATE. All results solver-only, not Lean-verified.
- 2026-12-31 09:20 UTC+8: driver PID 615774 alive, 7/7 workers, events resumed 09:19 after another box-suspension gap (08:41–~09:13; process elapsed << wall-clock). No restart needed. Global 1163 nodes (TRUE 48 / FALSE 105 / SPLIT 25 / RUNNING 7 / PENDING 978). pos12_J8: W:J7 subtree TRUE 48 / FALSE 52 / SPLIT 13 / RUNNING 6 / PENDING 523; W:J9 subtree FALSE 53 / SPLIT 5 / RUNNING 1 / PENDING 143 (no TRUE yet). No CANDIDATE. All results solver-only, not Lean-verified.
- 2026-12-31 12:20 UTC+8: driver PID 615774 alive, 7/7 workers, solver children all < 4 min elapsed. Another box-suspension gap 11:46–~12:14 (events gap; children restarted 12:14–12:18). Event gaps so far total roughly 11 h of the 12.6 h since start, so the search only advances while the box is awake (about 1–2 h of real compute so far). Global 1352 nodes (TRUE 57 / FALSE 128 / SPLIT 29 / RUNNING 7 / PENDING 1131). pos12_J8: W:J7 open (Black replies 21 FALSE / 6 SPLIT / 34 PENDING; B:J9, B:F10, B:G11, B:I11 have many TRUE White-reply children but each still has an unresolved White reply). W:J9 open (23 FALSE / 2 SPLIT / 36 PENDING, no TRUE yet). Other roots not yet started. No CANDIDATE. All results solver-only, not Lean-verified.
- 2026-12-31 12:19 UTC+8: Added fair scheduling to driver.py: up to 3 workers for pos12_J8, 2 for alt10_H10, 2 shared among other roots. Driver restarted as PID 643849, preserving state.
- 2026-12-31 15:20 UTC+8: driver PID 643849 alive (fair scheduling), 7/7 workers, solver children all < 6 min elapsed and new ones spawning. Another box-suspension gap 12:26–~15:13 (no events; STATUS "worker seconds" include the suspended wall-clock time, not real compute). No restart needed. Global 1693 nodes (TRUE 61 / FALSE 151 / SPLIT 36 / PRUNED 60 / RUNNING 7 / PENDING 1378). pos12_J8: W:J7 subtree TRUE 58 / FALSE 72 / SPLIT 15 / PRUNED 60 / PENDING 623; W:J9 subtree FALSE 62 / SPLIT 5 / PENDING 135 (no TRUE yet). alt10_H10 subtree FALSE 6 / SPLIT 7 / PENDING 218. Queue ample. No CANDIDATE. All results solver-only, not Lean-verified.
- 2026-12-31 18:17 UTC+8: driver PID 643849 alive, 7/7 workers, solver children all < 3 min elapsed. Box-suspension gaps 15:20–15:56 and 15:58–18:01 (no events). No restart needed. Global 2777 nodes (TRUE 127 / FALSE 254 / SPLIT 52 / PRUNED 307 / RUNNING 6 / PENDING 2031). pos12_J8: W:J7 subtree TRUE 71 / FALSE 95 / SPLIT 17 / PRUNED 121 / PENDING 724; W:J9 subtree FALSE 71 / SPLIT 6 / PENDING 125 (still no TRUE). alt10_H10 TRUE 17 / FALSE 47 / PENDING 224; alt10_H11 TRUE 13 / PENDING 210; alt10_J8 TRUE 1 / PENDING 224. Queue ample. No CANDIDATE. All results solver-only, not Lean-verified.
- 2026-12-31 19:20 UTC+8: driver PID 643849 alive, 7/7 workers, no restart needed. Global 3756 nodes (TRUE 257 / FALSE 491 / SPLIT 54 / PRUNED 1062 / RUNNING 7 / PENDING 1885). Milestone (solver-only): pos12_J8__W_J7 propagated TRUE at 18:33 via B:H11, so pos12_J8 now has only W:J9 open (still no TRUE child). alt10_H11 21 TRUE / 33 PENDING White replies; alt10_J8 8 TRUE / 46 PENDING; alt10_F9 2 TRUE. No CANDIDATE. Not Lean-verified.

## Method Switch (2026-12-31 19:30 UTC+8)
- Intentionally stopped old campaign driver (`solver/campaign/STOP`, confirmed no driver or solver processes running; state files preserved).
- Switched per Magnus's request to **backward-from-exceptions repair + threat-space search** in `solver/repair/`.
- Live status: `solver/repair/STATUS.md`.

## Backward-from-Exceptions + Threat-Space Search Results (2026-12-31 20:44 UTC+8) — [SUPERSEDED: search hypothesis only]
> **Superseded notice (post-review)**: The "Exact Full-Board Closure / must branch at ply 9 or earlier" claim below is an **unverified search hypothesis**, not an established lower bound. Original per-scan outputs were not saved, local subtree costs (e.g. ply-21 F11 = 27, J11 = 3, sum 30) were conflated with total cost 30, and pre-fix cost-DP code could turn timeouts into false `>= 30` bounds. Kept below only as a historical log.

- **Exact Full-Board Closure (Historical claim — SUPERSEDED, unverified search hypothesis)**:
  - **Ply 19–31 (`after18` and all 74 Black branch points below it)**: exact min cost = **30** (`B:H11`, `B:F9`, `B:H12` are unique ply-33 winners on the full board).
  - **Ply 17 (`after16`)**: exact min cost = **30** (only `G11`=30 and `F10` >= 30 win ply-33; all other 207 moves FALSE).
  - **Ply 15 (`after14`)**: exact min cost = **30** (`E7` unique ply-33 winner; 210/211 FALSE).
  - **Ply 13 (`after12`)**: exact min cost = **30** (`G8` unique ply-33 winner; 212/213 FALSE).
  - **Ply 11 (`after10`)**: exact min cost = **30** (213/215 FALSE; `J7`=30; `G7` -> forced `W:G8, B:H9, W:F11` -> 210/211 FALSE, sole survivor `B:J10` has `W:E10=3` and `W:F9 >= 30`).
  - **Conclusion (solver-only)**: Any reduction below 30 exceptions under ply-33 on the diagonal opening `H8/I9` **must** branch at **ply 9 or earlier** (`alternative08`, `after08`, `after06`, `after04`, `after02`).
- **`pos12_J8__W_J9` (under `alternative08`, ply 15)**:
  - Full-board ply-33 gate eliminated 188/211 Black moves; among the 23 survivors, 5 had 209/210 White replies ply-31 PROVED (only 1 open reply each: `H11/H10`, `K6/J7`, `J7/K6`, `K8/L8`, `L8/K8`).
  - Fast VCT + exact ply-19 follow-up found `H11/H10 + B:F9` has 206/208 White replies ply-31 PROVED (only `W:E8` and `W:I12` open, both still open at ply-33; `W:I12` disproved at ply-31), while `H11/H10 + B:I12` and `K8/L8 + B:F9` were refuted at ply-33.
- **Persistent Detached Corridor Engine Running**:
  - `solver/repair/corridor_engine.py` (PID **818577**, detached via `setsid`, 7 workers, auto-stops at `2027-01-01 00:00:00 UTC+8` or on `solver/repair/STOP`).
  - State: `solver/repair/corridor_state.json`, log: `solver/repair/corridor_engine.log`, status: `solver/repair/STATUS.md`, candidate alert: `solver/repair/CANDIDATE.json`.
  - Seeded with Lean-certified roots `alternative08`, `after08`, `after06`, `after04`; already expanded `alternative08` (`H9:2, J7:3, F9:3, F11:3, H11:3, ...`) and actively diving into `alternative08__B_H9__W_F11` (`alt10`).
- **Lean-Verified Status**: Baseline 30 exceptions/diagonal (120 total) intact. Nothing new Lean-verified yet.


## Final Summary (2027-01-01 00:25 UTC+8) — deadline reached

Campaign deadline was 2027-01-01 00:00 UTC+8. This is the closing record.

### Processes
- `solver/campaign/driver.py` remained stopped (`solver/campaign/STOP` present since 2026-12-31 19:30 UTC+8). It was not restarted.
- `solver/repair/corridor_engine.py` (PID 818577) stopped itself. Last log line: `[2027-01-01 00:20:58 UTC+8] Reached hard deadline 2027-01-01 00:00 UTC+8. Stopping.` The deadline is checked between node expansions, so the expansion that began at 23:54:22 finished at 00:20:58 and then the engine exited.
- At 2027-01-01 00:25 UTC+8, no processes from `solver/campaign` or `solver/repair` were running. Nothing had to be killed.
- `solver/repair/STATUS.md` still says the corridor engine is running; that sentence is stale. The process is gone.
- No `solver/repair/CANDIDATE.json` and no `solver/campaign/CANDIDATE`.

### What was found
- **No Black strategy with fewer than 30 exception histories per diagonal reply was found under the ply-33 rule.** `stats.solved_lt30 = 0`, `stats.proved0 = 0`.
- Nothing new was encoded in Lean. The relaxed ply-35 result (`at_most_96_exceptions_ply35`) does not count toward this goal.

### Lean-verified (rechecked 2027-01-01 00:25 UTC+8)
- `lake --no-cache --wfail build`: exit 0, `Build completed successfully (58 jobs)`.
- `lake env lean -DwarningAsError=true Audit.lean`: exit 0. `No project axioms. All theorem dependencies passed.`
- `lake env lean -DwarningAsError=true Tests.lean`: exit 0.
- Baseline still holds: `Gomoku.at_most_120_exceptions` (30 exceptions per diagonal, 120 total) and `Gomoku.first_player_wins : Force 33 Turn.black empty empty`.
- `solver/backup_ply35_96.patch` is still present (22380 bytes, sha256 `660ee5b7e526c5eeb2ea2ff423e33f117c4f711ddcafa637ec420cc671c215cc`).
- These checks confirm the existing baseline. They do not prove a reduction below 30.

### Solver-only, recorded earlier (not re-run in this closing check, not Lean-verified)
- **[SUPERSEDED — search hypothesis only]** Earlier notes at 2026-12-31 20:44 UTC+8 claimed ply 11 through ply 31 (`after10` … `after18`) had minimum total exception cost 30 and any reduction must branch at ply 9 or earlier. That is **not** established: subtree costs sum (e.g. ply-21 F11 = 27 and J11 = 3), per-scan logs were not kept, and pre-fix cost-DP code conflated timeouts with `>= 30` lower bounds.
- Old enumeration driver `solver/campaign/state.json` at stop time: 3874 nodes (PENDING 1893 / PRUNED 1062 / FALSE 574 / TRUE 288 / SPLIT 57). Its README notes that `FALSE` from `min_exc_v2` means no strategy below 30 was found among near2 candidates, not that Black cannot win by ply 33. Those FALSE labels are not a full-board refutation.
- At 19:20 UTC+8 the old driver had `pos12_J8__W_J7` propagated TRUE, with `W:J9` still open. That partial progress was not a <30 candidate and was not Lean-verified.

### Corridor engine at shutdown (solver-only, incomplete)
From `solver/repair/corridor_state.json` and `corridor_engine.log`:
- BLACK nodes: EXPANDED 18, PENDING 91, DEAD 25 (total 134). MOVE nodes: 88, all still marked OPEN.
- Stats: expanded=18, proved0=0, solved_lt30=0, dead=25.
- Roots: `alternative08` (ply 9) EXPANDED; `after08` (ply 9), `after06` (ply 7), `after04` (ply 5) still PENDING and never expanded. `after02` was not a corridor root.
- `alternative08` kept only `B:H9` (recorded open White replies: 2). Other ply-9 moves listed in its note (`J7:3, F9:3, F11:3, H11:3, E8:4, H10:4, H7:5`) were not expanded.
- Under `alternative08__B_H9`, White replies `J7` and `F11` were recorded as open. `W:J7` is still PENDING. The search continued under `W:F11` (`alt10`).
- 25 BLACK leaves are DEAD: 21 noted `v298 FALSE at ply-33`, 3 noted `v298 FALSE at H33=17`, 1 noted `exact endgame cost >= 30`.
- Propagation did not update parent MOVE nodes: 25 MOVE nodes have a DEAD child but remain OPEN. Two expanded BLACK positions have every kept move ending in a DEAD child, yet those parents are still EXPANDED:
  - `alternative08__B_H9__W_F11__B_H7__W_H6__B_H11__W_H10__B_F9__W_E8` (kept K6, J7, D9, E9, K10, I12)
  - `alternative08__B_H9__W_F11__B_H7__W_H6__B_J7__W_K6__B_J9__W_K10` (kept F5, G6, J8, H10, J10, H11)
  This refutes only the kept corridor moves at those two positions. It does not refute Black moves the engine did not keep.

### Coverage limits (do not overstate)
- Corridor expansion proposes Black moves from the near2 neighborhood only.
- The PASS-gate keeps a Black move only if `v295` returns PROVED within about 1 second. A timeout is not a disproof, so a viable move can be skipped.
- It then keeps only tight corridors: up to 6 moves with at most 2 unresolved White replies, otherwise the top 3 moves with at most 6.
- Unresolved White replies are those `v295` did not prove, including timeouts, so an "open" count is not an exact exception count.
- Therefore the unfinished corridor search neither finds nor rules out a ply-33 strategy with fewer than 30 exceptions per diagonal.

### What remains open
- Whether a ply-33 strategy with fewer than 30 exceptions per diagonal exists, especially by branching at ply 9 or earlier: `alternative08` moves other than H9, `after08`, `after06`, `after04`, and `after02`.
- The pending corridor frontier: 91 PENDING BLACK nodes (ply 19: 42, ply 17: 32, ply 15: 7, ply 13: 6, and one each at ply 11, 9, 7, 5).
- `pos12_J8` after White `J9`, left open when the old driver was stopped.
- Any future candidate would still need full coverage of every legal White reply, including distant squares, and then Lean verification. None reached that stage.
