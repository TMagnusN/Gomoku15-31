import Gomoku
/-! Small kernel checks of rules, indexing and rejection behaviour. -/

namespace Gomoku.Tests

-- The right four cells of a row do not connect to the next row.
example : Valid 10 := by unfold Valid; decide +kernel
example : ¬ Valid 11 := by unfold Valid; decide +kernel
example : ¬ Valid (225 + 3) := by unfold Valid; decide +kernel
example : Valid (225 + 4) := by unfold Valid; decide +kernel
example : ¬ Valid 900 := by unfold Valid; decide +kernel

-- Four black stones need the fifth at 4. The same move cannot be
-- played if even one board represented by the branch may already use it.
example : completes 15 4 0 = true := by decide +kernel
example : completes 15 5 0 = false := by decide +kernel
example : ready 15 (bit 4) 4 = false := by decide +kernel
example : ready 15 0 3 = false := by decide +kernel

-- Four actual White stones must be blocked. An alternative among the
-- same four cells counts for just one stone.
private def fourWhite :=
  [0, 1, 2, 3].foldl (fun t x => raiseRisk t (through x)) initialLines

example : safe fourWhite = false := by decide +kernel
example : safe (block fourWhite 4) = true := by decide +kernel
example : safe (block fourWhite 5) = false := by decide +kernel
example : safe (raiseRisk initialLines (spread 15)) = true := by decide +kernel

-- A broken or out-of-time threat cannot cover any response.
example : run (.threat 4 0) 0 15 0 0 initialLines = 0 := by decide +kernel
example : run (.threat 5 0) 1 15 0 0 initialLines = 0 := by decide +kernel
example : run (.threat 4 0) 1 15 0 0 initialLines = board ^^^ bit 4 := by decide +kernel
example : full 15 0 (board ^^^ bit 4) = false := by decide +kernel

example : ((List.range 900).filter fun i => decide (Valid i)).length = 572 := by
  decide +kernel

example : (((List.range 225).erase 112).map rep).eraseDups.length = 35 := by
  decide +kernel

example : (((List.range 225).erase 112).filter fun y => rep y != 128).length = 220 := by
  decide +kernel

example : ((List.range 225).filter fun y => rep y == 128) = [96, 98, 126, 128] := by
  decide +kernel

open Rules

-- Six contiguous stones contain a winning segment.
example : Rules.Five (fun p => p.1 = 4 ∧ 7 ≤ p.2 ∧ p.2 ≤ 12) := by
  refine ⟨(4, 7), .right, by simp [Fits], ?_⟩
  intro j hj
  simp [along]
  omega

-- White has won and cannot be forced to play on.
example : ¬ Force 1 .white (fun p => p.1 % 2 = 0) (fun p => p.1 % 2 = 1) := by
  intro h
  exact h.1 ⟨(1, 0), .right, by simp [Fits], fun _ _ => rfl⟩

private def stripe (p : Point) : Prop := (p.1 + 2 * p.2) % 4 < 2
private def blackDraw (p : Point) := Inside p ∧ stripe p
private def whiteDraw (p : Point) := Inside p ∧ ¬ stripe p

private theorem no_run (q : Point → Prop) (hq : q = stripe ∨ q = fun p => ¬ stripe p) :
    ¬ Rules.Five (fun p => Inside p ∧ q p) := by
  rintro ⟨p, d, fits, stones⟩
  have x := (stones 0 (by decide)).2
  have y := (stones 1 (by decide)).2
  have z := (stones 2 (by decide)).2
  rcases hq with rfl | rfl <;> cases d <;>
    simp [Fits, stripe, along] at fits x y z <;> omega

-- A full, draw-coloured board with no five cannot give a vacuous victory.
example : ¬ Rules.Five whiteDraw := no_run _ (.inr rfl)

example (n : Nat) (s : Turn) : ¬ Force n s blackDraw whiteDraw := by
  have noBlack : ¬ Rules.Five blackDraw := no_run stripe (.inl rfl)
  have fullBoard : ∀ p, ¬ Legal blackDraw whiteDraw p := by
    rintro p ⟨hp, b, w⟩
    exact w ⟨hp, fun v => b ⟨hp, v⟩⟩
  intro h
  cases n with
  | zero => exact noBlack h.1
  | succ n =>
    rw [Force.eq_def] at h
    have step := h.2.resolve_left noBlack
    cases s with
    | black => obtain ⟨p, hp, _⟩ := step; exact fullBoard _ hp
    | white => obtain ⟨⟨p,hp⟩, _⟩ := step; exact fullBoard _ hp

end Gomoku.Tests

namespace Gomoku.Tests

open Gomoku.Rules Gomoku.Slant

-- With no exceptions, the definition agrees with the ordinary 31-ply bound.
example : FewLate 16 0 empty empty ↔ Force 31 .black empty empty :=
  no_exceptions_iff (k := 15)

example : FewLate 16 120 empty empty := at_most_120_exceptions

example : Force 33 .black empty empty :=
  FewLate.bound (k := 15) (c := 120) at_most_120_exceptions

-- Check the bridge theorem with the exact remaining position as a premise.
example (h : alternative08.Win 12) : Force 31 .black empty empty := within31_if h

-- An empty branch list cannot account for a legal White reply.
example : Ending.check 7 after18 (.move 157 none []) = false := by decide +kernel

example : Ending.count 7 ending ≠ 29 := by decide +kernel

end Gomoku.Tests
