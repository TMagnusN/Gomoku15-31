# Gomoku15-31 Ply-33 Persistent Campaign

## Objective & Standing Order
- **Rule**: Original **ply-33** rule (`extra_k = 1`). Every line must win by **ply 33**; exceptions are White's first 15-move histories that fail to win by **ply 31**.
- **Goal**: Find a Black strategy from `after02` (`H8/I9`) with **fewer than 30 exceptions per diagonal** (ideally **0**).
- **Deadline**: Runs continuously until **2027-01-01 00:00:00 UTC+8** (epoch `1798732800`), when the driver stops itself cleanly.
- **Ply-35 work is dropped**; do **not** delete `/workspace/gomoku15-research/solver/backup_ply35_96.patch`.
- **Local only**: Do not push to GitHub or open PRs.

## Quick Supervisor Commands
All paths below are under `/workspace/gomoku15-research/solver/campaign/`.

### 1. Check Status
```bash
# Check if setup is still in progress (should NOT exist once running)
ls -la /workspace/gomoku15-research/solver/campaign/SETUP_IN_PROGRESS

# Check if a <30 candidate was found!
ls -la /workspace/gomoku15-research/solver/campaign/CANDIDATE && cat /workspace/gomoku15-research/solver/campaign/CANDIDATE

# Read live status table
cat /workspace/gomoku15-research/solver/campaign/STATUS.md

# Check driver PID, lock file, and active solver processes
cat /workspace/gomoku15-research/solver/campaign/driver.pid /workspace/gomoku15-research/solver/campaign/driver.lock
pgrep -af "driver.py|gomoku_v29|min_exc_v2"
free -h

# Recent events
tail -n 30 /workspace/gomoku15-research/solver/campaign/events.jsonl
```

### 2. Stop Cleanly
```bash
touch /workspace/gomoku15-research/solver/campaign/STOP
# Wait ~5s for driver to terminate child solvers, flush state.json, and exit.
# Remove STOP before restarting:
rm -f /workspace/gomoku15-research/solver/campaign/STOP
```

### 3. Start / Restart Detached
```bash
rm -f /workspace/gomoku15-research/solver/campaign/STOP
setsid nohup python3 /workspace/gomoku15-research/solver/campaign/driver.py run \
  >> /workspace/gomoku15-research/solver/campaign/driver.out 2>&1 < /dev/null &
```
The driver uses `fcntl.flock` on `driver.lock`, so starting a second copy safely exits without corrupting `state.json`. Any `RUNNING` nodes from a crash are automatically reset to `PENDING` on restart.

### 4. Add New Positions While Running
```bash
python3 /workspace/gomoku15-research/solver/campaign/driver.py add \
  --id my_pos --name "Description" \
  --b 112,126,141,113,127,142 --w 128,98,143,111,155 \
  --turn 2 --priority 15 --require-all-white
```
Appends to `add_queue.jsonl`, which the running driver ingests automatically within ~1–5 seconds (no restart needed).

## Architecture & Resource Limits
- **Workers**: `7` concurrent workers (on 8-core box), `--tt-bits 20` (~128–256 MB per worker, safely well under 15 GiB RAM).
- **AND/OR Tree**: `turn=1` (Black) = OR node; `turn=2` (White) = AND node. `TRUE`/`FALSE` propagate upward automatically, pruning decided subtrees.
- **Solver Budgets**:
  - `turn=1, stones>=20`: `min_exc_v2` (`ek=1, lim=30, 80M nodes, 300s`), fallback V298 (`25M nodes, 600s`), then auto-split.
  - `turn=1, stones<=18`: V295 DF-PN (`900s = 15 min`), plus V298 (`600s`) if `stones>=16`, then auto-split into ranked `near2` Black moves.
  - `turn=2`: terminal 5 / double-4 / forced single-4 check in Python, then V298 (`600s` if `stones>=15`, `180s` if `<=13`), then auto-split into ranked `near2` + `A1` White replies.
- **Coverage Note**: Solver scans enumerate `near2` (+ `A1` pass for White) and are **solver-only** until Lean-verified.

## Coordinate Convention & Canonical Board Indices
- `idx = (row - 1) * 15 + (col - 'A')`, where `A=0..O=14`, `row=1..15` (`A1=0`, `H8=112`, `O15=224`).
- **`after02`** (2 stones): `B=[112(H8)]`, `W=[128(I9)]`
- **`after06`** (6 stones): `B=[112(H8), 126(G9), 141(G10)]`, `W=[128(I9), 98(I7), 143(I10)]`
- **`after08`** (8 stones): `after06 + B:158(I11), W:97(H7)`
- **`after10`** (10 stones): `after08 + B:113(I8), W:95(F7)`
- **`alternative08`** (8 stones): `after06 + B:113(I8), W:111(G8)` (Lean-certified in `Gomoku/Openings/I9.lean`)
- **`alt10`** (10 stones): `alternative08 + B:127(H9), W:155(F11)`
- **`pos12`** (12 stones): `alt10 + B:97(H7), W:82(H6)`
- **`a10_leaf14`** (14 stones): `after10 + B:96(G7), W:111(G8) + B:127(H9), W:155(F11)`

## If `CANDIDATE` Appears
1. Confirm **every legal White reply** along the entire path from `after02` is covered (including distant squares, not just `near2`), and verify total exceptions `< 30` under `extra_k = 1` (ply 33).
2. Encode the strategy in Lean 4 (keeping original theorems valid), run `lake --no-cache --wfail build`, `Audit.lean`, and `Tests.lean`.
3. Report verified results cleanly without pushing to GitHub.

## Supervisor notes
- Supervisor lock: atomically create the directory `supervisor.lock.d` in this folder (`mkdir supervisor.lock.d`). If it exists and is under 90 minutes old, another supervisor is active. Remove it when finished.
- A `CANDIDATE` entry only covers that root's subtree. Before reporting, confirm every other White reply between the deviation point and the root (e.g. for pos12 roots, the replies at alternative08 and alt10), all legal White replies including distant ones, and that the combined exception count is below 30.
- `FALSE` from min_exc_v2 means no strategy below 30 exceptions was found among near2 candidates, not necessarily that Black cannot win by ply 33.


## Stopped (2026-12-31 19:30 UTC+8)
Intentionally stopped via `STOP` file at 2026-12-31 19:30 UTC+8 per Magnus's instruction to switch from blind enumeration to backward-from-exceptions repair + threat-space search (see `solver/repair/`). All campaign state files preserved.
