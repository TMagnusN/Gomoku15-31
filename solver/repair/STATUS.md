# Repair Campaign Status

Last updated: 2027-01-01 00:20:58 UTC+8
Phase: Threat-Space Forced-Corridor + Exact Endgame Cost-DP Explorer (`corridor_engine.py`)
Running processes: NONE (historical snapshot; PID 818577 exited at 2027-01-01 00:20:58 UTC+8)

## Prior Scan Hypothesis (SUPERSEDED — Unverified)
- Historical entry claimed ply 11..31 (`after10`..`after18`) had exact minimum cost 30 and any reduction must branch at ply 9 or earlier. That claim is **superseded** and should be treated only as an unverified search hypothesis: per-scan outputs were not saved, subtree costs sum rather than each being 30 (e.g. ply-21 F11 = 27, J11 = 3), and pre-fix cost-DP code could turn timeouts into false `>= 30` lower bounds.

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
