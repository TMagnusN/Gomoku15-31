# A Lean proof for 15 × 15 freestyle Gomoku

Black can open at H8 and **force a win by ply 33**. One strategy wins by ply 31 except for at most 120 ordered sequences of White’s first 15 moves. The bound counts both players’ moves.

A win by ply 31 against every defence remains unproved here. The 120 sequences are an upper bound on the exceptions for one strategy. The proof does not establish that any exception is necessary.

Both players win with five or more consecutive stones. There are no forbidden moves, swaps or passes. A full board without a five is a draw. See [the rules](Gomoku/Rules.lean).

## Results

- [Gomoku.lean](Gomoku.lean) contains `at_most_120_exceptions`, `first_player_wins` and the conditional `within31_if`.
- [Exceptions.lean](Gomoku/Exceptions.lean) states the history bound in board coordinates. The theorem `no_exceptions_iff` identifies zero exceptions with the ordinary deadline.
- [I9.lean](Gomoku/Openings/I9.lean) records the diagonal opening. The four diagonal replies each receive a budget of 30 histories. The other 220 replies receive zero. [Endgame.lean](Gomoku/Endgame.lean) supplies the final tree.
- The conditional theorem `within31_if` reduces the 31-ply goal to one position. A win using 12 more Black stones after `H8 G7 I7 G9 I6 G6 G8 I8` would suffice. These coordinates are rotated 180 degrees from the proof’s row-major indices.

## Reproduce

Use Lean 4.37.1. The proof has no external package dependencies. Run these commands from this directory.

```sh
lake --no-cache --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Tests.lean
```

The [build](verification/build.log), [axiom audit](verification/axioms.log) and [tests](verification/tests.log) passed. The audit covers 7,131 theorems, with only `propext`, `Classical.choice` and `Quot.sound` permitted. The additional command `lake env leanchecker --fresh -v Gomoku` replays the entire import closure in an empty environment. It is included in `./verify.ps1`. The final 120-history version has not had this additional replay.

## Inputs

The 34 direct openings and the starting diagonal strategy derive from [UnknownGlyph v1.1.0](https://github.com/UnknownGlyph/gomoku15-exact-bounds/releases/tag/v1.1.0) under the [MIT licence](data/LICENSE). The diagonal tree was re-searched and split into nine tables plus the final Lean term. The search used UnknownGlyph’s solvers, [Rapfi](https://github.com/dotb1ue/rapfi) and [KataGomo](https://github.com/hzyhhzy/KataGomo). These programs are unnecessary for verification. [Replay.lean](Gomoku/Replay.lean) builds proof terms from untrusted data. The Lean kernel checks the terms. The [input hashes](verification/strategy.sha256) are relative to the data directory.

## License

[MIT](LICENSE) © 2026 Magnus. The derived strategy data retain [UnknownGlyph’s MIT notice](data/LICENSE).
