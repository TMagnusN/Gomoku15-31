import Gomoku.Openings.I9

/- The solver must never return LOWER_BOUND at 28 or 30 for the position
   ply23_F11_I12. We extract the original ply-33 certificate at each branch. -/
namespace NestedTimeout
open Gomoku Gomoku.Slant
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def pick (y : Nat) : Ending → Ending
  | .move _ _ xs => ((xs.find? (fun p => p.1 == y)).map Prod.snd).getD (.move 0 none [])
  | .last .. => .move 0 none []

def parent := (after18.next 157 155).next 125 173
def tree := pick 173 (pick 155 ending)
def j9 := parent.next 172 129
def h6 := parent.next 172 82

theorem parent_valid : parent.Valid := by
  have start : after18.Valid := step17.next (by decide +kernel)
  unfold parent
  repeat' first | exact start | apply Position.extend | (unfold Free; decide +kernel)

theorem parent_budget : Quota 5 parent.black parent.white 27 := by
  rw [← show Ending.count 5 tree = 27 by decide +kernel]
  exact Ending.sound parent_valid (by decide +kernel)

theorem j9_budget : Quota 4 j9.black j9.white 3 := by
  have ok : j9.Valid :=
    Position.extend parent_valid (by unfold Free; decide +kernel) (by unfold Free; decide +kernel)
  rw [← show Ending.count 4 (pick 129 tree) = 3 by decide +kernel]
  exact Ending.sound ok (by decide +kernel)

theorem h6_budget : Quota 4 h6.black h6.white 1 := by
  have ok : h6.Valid :=
    Position.extend parent_valid (by unfold Free; decide +kernel) (by unfold Free; decide +kernel)
  rw [← show Ending.count 4 (pick 82 tree) = 1 by decide +kernel]
  exact Ending.sound ok (by decide +kernel)

theorem parent_below (limit : Nat) (h : limit = 28 ∨ limit = 30) :
    ∃ k < limit, Quota 5 parent.black parent.white k :=
  ⟨27, by omega, parent_budget⟩

#print axioms parent_below
#print axioms j9_budget
#print axioms h6_budget
end NestedTimeout
