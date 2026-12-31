# Repair Campaign Status

Last updated: 2027-01-01 00:20:58 UTC+8
Phase: Threat-Space Forced-Corridor + Exact Endgame Cost-DP Explorer (`corridor_engine.py`)
Running processes: `corridor_engine.py` (PID 818577, detached, log: `solver/repair/corridor_engine.log`, 7 workers, auto-stops 2027-01-01 00:00 UTC+8)

## Completed Full-Board Exact Closure (Solver-Only, ALL 225 squares, zero near2 restriction)
- **Ply 11..31 (`after10`, `after12`, `after14`, `after16`, `after18`)**: Exact full-board min cost = **30**. Any reduction below 30 must branch at ply 9 or earlier (`alternative08`, `after08`, `after06`, `after04`, `after02`).

## Corridor Explorer Live Progress (Solver-Only)
- BLACK nodes: {'EXPANDED': 18, 'PENDING': 91, 'DEAD': 25} (total=134)
- Stats: expanded=18, proved0=0, solved_lt30=0, dead=25
- Roots:
- `alternative08` (ply 9): status=`EXPANDED`, cost=`None`, note: pass=34 top=[H9:2, J7:3, F9:3, F11:3, H11:3, E8:4, H10:4, H7:5]
- `after08` (ply 9): status=`PENDING`, cost=`None`, note: 
- `after06` (ply 7): status=`PENDING`, cost=`None`, note: 
- `after04` (ply 5): status=`PENDING`, cost=`None`, note: 

## Candidate Alert (`CANDIDATE.json`)
NONE

## Lean-Verified Status
- Baseline 30 exceptions/diagonal (120 total) intact. Nothing new Lean-verified yet.
