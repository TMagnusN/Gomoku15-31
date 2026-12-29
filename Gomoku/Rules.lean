import Init

/-!
15 × 15 freestyle Gomoku. Coordinates start at zero. Black and White
alternate placing one stone on a vacant point. There are no opening
restrictions, forbidden moves, swaps or passes.
-/

namespace Gomoku.Rules

abbrev Point := Nat × Nat
abbrev Grid := Point → Prop

def Inside (p : Point) : Prop := p.1 < 15 ∧ p.2 < 15
def empty : Grid := fun _ => False
def place (s : Grid) (p : Point) : Grid := fun q => s q ∨ p = q
def Legal (b w : Grid) (p : Point) : Prop := Inside p ∧ ¬ b p ∧ ¬ w p

inductive Direction where
  | right | downLeft | down | downRight

/-- Both endpoints, including the left endpoint of a descending diagonal,
    must be on the board. Rows increase downwards. -/
def Fits (p : Point) : Direction → Prop
  | .right => p.1 < 15 ∧ p.2 + 4 < 15
  | .downLeft => p.1 + 4 < 15 ∧ 4 ≤ p.2 ∧ p.2 < 15
  | .down => p.1 + 4 < 15 ∧ p.2 < 15
  | .downRight => p.1 + 4 < 15 ∧ p.2 + 4 < 15

def along (p : Point) (d : Direction) (j : Nat) : Point :=
  match d with
  | .right => (p.1, p.2 + j)
  | .downLeft => (p.1 + j, p.2 - j)
  | .down => (p.1 + j, p.2)
  | .downRight => (p.1 + j, p.2 + j)

/-- A longer run also contains a winning segment. -/
def Five (s : Grid) : Prop :=
  ∃ p d, Fits p d ∧ ∀ j : Nat, j < 5 → s (along p d j)

inductive Turn where
  | black | white

/-- Black can force a win in at most the given number of total moves.
    Each turn consumes one move. A win ends play immediately. The White
    case requires a vacancy, so a full board without a five is a draw. -/
def Force : Nat → Turn → Grid → Grid → Prop
  | 0, _, b, w => Five b ∧ ¬ Five w
  | d + 1, turn, b, w =>
    ¬ Five w ∧ (Five b ∨
      match turn with
      | .black => ∃ p, Legal b w p ∧ Force d .white (place b p) w
      | .white => (∃ p, Legal b w p) ∧ ∀ p, Legal b w p → Force d .black b (place w p))

end Gomoku.Rules
