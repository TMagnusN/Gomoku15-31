import Gomoku.Openings.I9
import Gomoku.Exceptions

namespace Review
open Gomoku Gomoku.Slant Gomoku.Rules
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- With one additional Black move, the new definition recovers the original.
theorem history_agrees (n : Nat) (a : History → Prop) (b w : Grid) :
    ByHistoryWith 2 n a b w ↔ ByHistory n a b w := by
  induction n using Nat.strongRecOn generalizing a b w with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [ByHistoryWith, ByHistory]
      simp only [ih (k + 1) (Nat.lt_succ_self _)]

theorem original_valid : Ending.checkWith 1 7 after18 ending = true := by decide +kernel
theorem relaxed_valid : Ending.checkWith 2 7 after18 ending35 = true := by decide +kernel
theorem original_rejects_new_tree : Ending.check 7 after18 ending35 = false := by decide +kernel
theorem tight_rejects_new_tree : Ending.checkWith 1 7 after18 ending35 = false := by decide +kernel

-- Count the explicit endgame leaves that fail the indicated local check.
def rejections (e : Nat) : Nat → Position → Ending → Nat
  | 0, _, _ => 0
  | 1, s, t => if Ending.checkWith e 1 s t then 0 else 1
  | n + 2, s, .move x _ xs =>
      (xs.map fun p => rejections e (n + 1) (s.next x p.1) p.2).sum
  | _ + 2, _, .last .. => 0

theorem three_at_tight_deadline : rejections 1 7 after18 ending35 = 3 := by decide +kernel
theorem none_at_relaxed_deadline : rejections 2 7 after18 ending35 = 0 := by decide +kernel

-- Costs of two specific ply-21 subtrees in the original certificate.
def pick (y : Nat) : Ending → Ending
  | .move _ _ xs => ((xs.find? (fun p => p.1 == y)).map Prod.snd).getD (.move 0 none [])
  | .last .. => .move 0 none []

def f11 := after18.next 157 155
def j11 := after18.next 157 159

theorem after18_valid : after18.Valid := step17.next (by decide +kernel)

theorem f11_cost : Quota 6 f11.black f11.white 27 := by
  rw [← show Ending.count 6 (pick 155 ending) = 27 by decide +kernel]
  have h : f11.Valid :=
    Position.extend after18_valid (by unfold Free; decide +kernel) (by unfold Free; decide +kernel)
  exact Ending.sound h (by decide +kernel)

theorem j11_cost : Quota 6 j11.black j11.white 3 := by
  rw [← show Ending.count 6 (pick 159 ending) = 3 by decide +kernel]
  have h : j11.Valid :=
    Position.extend after18_valid (by unfold Free; decide +kernel) (by unfold Free; decide +kernel)
  exact Ending.sound h (by decide +kernel)

#print axioms history_agrees
#print axioms three_at_tight_deadline
#print axioms f11_cost
#print axioms j11_cost
end Review

namespace Review
open Gomoku Gomoku.Slant
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- The first row of solver/repair/exceptions.json, used in the timeout test.
def fixture := ((((f11.next 125 173).next 172 82).next 114 115).next 159 160).next 144 129

def fixtureLeaf := pick 129 (pick 160 (pick 115 (pick 82 (pick 173 (pick 155 ending)))))

theorem fixture_valid : fixture.Valid := by
  unfold fixture f11
  repeat' first | exact after18_valid | apply Position.extend | (unfold Free; decide +kernel)

theorem fixture_upper_bound : Quota 1 fixture.black fixture.white 1 := by
  rw [← show Ending.count 1 fixtureLeaf = 1 by decide +kernel]
  exact Ending.sound fixture_valid (by decide +kernel)

#print axioms fixture_upper_bound
end Review
