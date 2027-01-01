import Gomoku.Rules

/- Regression for solver/campaign/driver.py at revision 28cc473.
   Coordinates use row first, from zero. Both predicates describe the board
   after H8 A1 I8 B1 J8 C1 O15 D1 K8. White moves next. -/
namespace Review
open Gomoku.Rules

def black (p : Point) := (p.1 = 7 ∧ 7 ≤ p.2 ∧ p.2 ≤ 10) ∨ p = (14,14)
def white (p : Point) := p.1 = 0 ∧ p.2 ≤ 3

theorem black_not_done : ¬ Five black := by
  rintro ⟨p, d, fits, all⟩
  have a := all 0 (by decide)
  have b := all 4 (by decide)
  cases d <;> simp [black, along, Fits, Prod.ext_iff] at fits a b <;> omega

theorem white_not_done : ¬ Five white := by
  rintro ⟨p, d, fits, all⟩
  have a := all 0 (by decide)
  have b := all 4 (by decide)
  cases d <;> simp [white, along, Fits] at fits a b <;> omega

theorem threats :
    Five (place black (7,6)) ∧ Five (place black (7,11)) := by
  constructor
  · refine ⟨(7,6), .right, by simp [Fits], ?_⟩
    intro j hj
    simp [along, place, black]
    omega
  · refine ⟨(7,7), .right, by simp [Fits], ?_⟩
    intro j hj
    simp [along, place, black]
    omega

theorem e1_wins : Legal black white (0,4) ∧ Five (place white (0,4)) := by
  refine ⟨by simp [Legal, Inside, black, white], (0,0), .right, by simp [Fits], ?_⟩
  intro j hj
  simp [along, place, white]
  omega

theorem no_black_win (k : Nat) : ¬ Force k .white black white := by
  intro h
  cases k with
  | zero => exact black_not_done h.1
  | succ n =>
    have next := (h.2.resolve_left black_not_done).2 (0,4) e1_wins.1
    cases n with
    | zero => exact next.2 e1_wins.2
    | succ n => exact next.1 e1_wins.2

#print axioms no_black_win
end Review
