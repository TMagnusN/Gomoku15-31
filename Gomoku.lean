import Gomoku.Assembly
import Gomoku.Encoding
import Gomoku.Strategy
import Gomoku.Openings.H9
import Gomoku.Openings.I9
import Gomoku.Openings.Ring2
import Gomoku.Openings.Ring3
import Gomoku.Openings.Ring4
import Gomoku.Openings.Ring5
import Gomoku.Openings.Ring6
import Gomoku.Openings.Ring7

/-!
Black opens at H8. Each row of the table covers a ring around H8,
up to transposition and reflection. Its entries carry the proofs for
specific White replies. The numerical bounds count both colours.
-/

namespace Gomoku

private def branches : List Branch :=
  [branch win127, branch win128,
   branch win142, branch win143, branch win144,
   branch win157, branch win158, branch win159, branch win160,
   branch win172, branch win173, branch win174, branch win175, branch win176,
   branch win187, branch win188, branch win189, branch win190, branch win191, branch win192,
   branch win202, branch win203, branch win204, branch win205, branch win206, branch win207, branch win208,
   branch win217, branch win218, branch win219, branch win220, branch win221, branch win222, branch win223, branch win224]

/-- Remaining Black moves after the first two stones. Only a White stone
    diagonally adjacent to H8 uses the larger bound. -/
private def allowance (y : Nat) : Nat :=
  if y = 96 ∨ y = 98 ∨ y = 126 ∨ y = 128 then 16 else 15

private theorem complete : Covered branches allowance := by decide +kernel

theorem every_reply (y : Nat) (hy : y < 225) (hne : y ≠ 112) :
    Wins 16 (bit 112) (bit y) :=
  (complete.answer y hy hne).more (by unfold allowance; split <;> decide)

theorem empty_win : Wins 17 0 0 :=
  center_win fun y hy hne =>
    (complete.representative y hy hne).more (by unfold allowance; split <;> decide)

open Rules

/-- Fixing Black's opening leaves at most 32 moves, starting with White. -/
theorem center_wins : Force 32 .white (place empty (7, 7)) empty :=
  from_center every_reply (by decide)

/-- For the 220 replies outside the four diagonal neighbours, at most
    29 further plies are needed, giving 31 plies from the empty board. -/
theorem other_replies {r c : Nat} (hr : r < 15) (hc : c < 15) (legal : (r, c) ≠ (7, 7))
    (far : (r ≠ 6 ∧ r ≠ 8) ∨ (c ≠ 6 ∧ c ≠ 8)) :
    Force 29 .black (place empty (7, 7)) (place empty (r, c)) := by
  have ne : 15 * r + c ≠ 112 := by
    intro h
    exact legal (Prod.ext (by simp; omega) (by simp; omega))
  have win := complete.answer (15 * r + c) (by omega) ne
  have small : allowance (15 * r + c) = 15 := by unfold allowance; split <;> omega
  rw [small] at win
  exact from_reply ⟨hr, hc⟩ win (by decide)

/-- Black can force a win by the 33rd ply against every legal defence. -/
theorem first_player_wins : Force 33 .black empty empty :=
  from_empty (k := 16) empty_win (by decide)

/-- A single strategy depending only on the current board suffices.
    Its opening is H8 and it uses at most 17 black stones. -/
theorem winning_strategy :
    ∃ f : Strategy, f empty empty = (7, 7) ∧ WinsWith f 17 empty empty :=
  strategy_of_center (n := 16) center_wins

/-- A 15-Black-move continuation for the canonical diagonal reply
    suffices for a 31-ply win from the empty board. -/
theorem center31_of_diagonal (h : Wins 15 (bit 112) (bit 128)) :
    Force 30 .white (place empty (7, 7)) empty := by
  apply from_center (k := 15) _ (by decide)
  intro y hy ne
  apply win_of_rep hy
  by_cases diag : rep y = 128
  · rw [diag]
    exact h
  have cap : allowance y = 15 := by
    unfold allowance
    split
    · rename_i near
      rcases near with rfl | rfl | rfl | rfl <;> exact False.elim (diag (by decide))
    · rfl
  simpa only [cap] using complete.representative y hy ne

/-- Sufficient condition for 31 plies. The remaining position is
    H8 G7 I7 G9 I6 G6 G8 I8, with Black to move. -/
theorem within31_if (h : Slant.alternative08.Win 12) :
    Force 31 .black empty empty := by
  have center := center31_of_diagonal (Slant.via_alternative h)
  rw [Force]
  refine ⟨?_, .inr ⟨(7, 7), by simp [Legal, Inside, empty], center⟩⟩
  rintro ⟨_, _, _, stones⟩
  exact stones 0 (by decide)

theorem strategy31_if (h : Slant.alternative08.Win 12) :
    ∃ f : Strategy, f empty empty = (7, 7) ∧ WinsWith f 16 empty empty :=
  strategy_of_center (n := 15) (center31_of_diagonal (Slant.via_alternative h))

private def diagonalFees : Allowances :=
  [(96, 30), (98, 30), (126, 30), (128, 30)]

theorem opening_quota : Quota 16 0 0 120 := by
  have first : Free 0 0 112 := by unfold Free; decide +kernel
  refine Quota.play (n := 14) 112 diagonalFees first ?_ ?_ ?_
  · exact ⟨0, by unfold Free; decide +kernel⟩
  · intro y _
    rw [show put 0 y = bit y from Nat.zero_or _]
    exact no_single_five _
  · intro y hy
    rw [show put 0 112 = bit 112 from Nat.zero_or _] at hy ⊢
    rw [show put 0 y = bit y from Nat.zero_or _]
    have ne : y ≠ 112 := by
      intro eq
      exact Bool.noConfusion (((bit_spec _ _).mpr eq.symm).symm.trans hy.2.1)
    by_cases diag : y = 96 ∨ y = 98 ∨ y = 126 ∨ y = 128
    · have paid : diagonalFees.fee y = 30 := by
        rcases diag with rfl | rfl | rfl | rfl <;> decide +kernel
      rw [paid]
      exact Opening.diagonal Slant.diagonal_quota diag
    · have free : diagonalFees.fee y = 0 := by
        simp only [diagonalFees, Allowances.fee]
        repeat' first | split | omega
      have cap : allowance y = 15 := by simp [allowance, diag]
      rw [free]
      have win := complete.answer y hy.1 ne
      rw [cap] at win
      exact .early win

/-- A single strategy wins by ply 31 except for at most 120 sequences
    of White's first fifteen moves. Every exception wins by ply 33. -/
theorem at_most_120_exceptions :
    ∃ exceptions : List History, exceptions.length ≤ 120 ∧
      (∀ plays ∈ exceptions, plays.length = 15) ∧
      ByHistory 16 (· ∈ exceptions) empty empty :=
  histories_from_empty opening_quota


private def diagonalFees_ply35 : Allowances :=
  [(96, 24), (98, 24), (126, 24), (128, 24)]

/-- Under a relaxed 35-ply deadline for exception lines (different from `opening_quota`,
    which enforces a 33-ply deadline), at most 96 exception histories (24 per diagonal)
    fail to win by ply 31, and every line wins by ply 35. -/
theorem opening_quota_ply35 : QuotaWith 2 16 0 0 96 := by
  have first : Free 0 0 112 := by unfold Free; decide +kernel
  refine QuotaWith.play (n := 14) 112 diagonalFees_ply35 first ?_ ?_ ?_
  · exact ⟨0, by unfold Free; decide +kernel⟩
  · intro y _
    rw [show put 0 y = bit y from Nat.zero_or _]
    exact no_single_five _
  · intro y hy
    rw [show put 0 112 = bit 112 from Nat.zero_or _] at hy ⊢
    rw [show put 0 y = bit y from Nat.zero_or _]
    have ne : y ≠ 112 := by
      intro eq
      exact Bool.noConfusion (((bit_spec _ _).mpr eq.symm).symm.trans hy.2.1)
    by_cases diag : y = 96 ∨ y = 98 ∨ y = 126 ∨ y = 128
    · have paid : diagonalFees_ply35.fee y = 24 := by
        rcases diag with rfl | rfl | rfl | rfl <;> decide +kernel
      rw [paid]
      exact Opening.diagonalWith Slant.diagonal_quota_ply35 diag
    · have free : diagonalFees_ply35.fee y = 0 := by
        simp only [diagonalFees_ply35, Allowances.fee]
        repeat' first | split | omega
      have cap : allowance y = 15 := by simp [allowance, diag]
      rw [free]
      have win := complete.answer y hy.1 ne
      rw [cap] at win
      exact .early win

/-- Relaxed-deadline theorem (distinct from `at_most_120_exceptions`): a single
    strategy wins by ply 31 except for at most 96 sequences of White's first
    fifteen moves (24 per diagonal reply), and every exception wins by ply 35. -/
theorem at_most_96_exceptions_ply35 :
    ∃ exceptions : List History, exceptions.length ≤ 96 ∧
      (∀ plays ∈ exceptions, plays.length = 15) ∧
      ByHistoryWith 4 16 (· ∈ exceptions) empty empty :=
  histories_from_empty_with opening_quota_ply35

theorem at_most_96_exceptions_ply35_bound : Force 35 .black empty empty :=
  FewLateWith.bound at_most_96_exceptions_ply35

end Gomoku
