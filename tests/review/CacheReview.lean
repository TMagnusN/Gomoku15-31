import Gomoku.Openings.I9

/- Regression for a cached upper bound in the ply-33 repair scripts.
   Take exceptions.json[0] and change White's final move from J9 to A1.
   Black can now play J9 and win at ply 31 without using any exception. -/
namespace CacheReview
open Gomoku Gomoku.Slant

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def position :=
  (((((after18.next 157 155).next 125 173).next 172 82).next 114 115).next 159 160).next 144 0

theorem valid : position.Valid := by
  have start : after18.Valid := step17.next (by decide +kernel)
  unfold position
  repeat' first | exact start | apply Position.extend | (unfold Free; decide +kernel)

def noLine (b : Nat) : Bool :=
  (List.range 900).all fun i => !(decide (Valid i) && (cells i).all (b.testBit ·))

theorem noLine_sound {b : Nat} (h : noLine b = true) : ¬ Five b := by
  rintro ⟨i, ok, hit⟩
  have all := (List.all_eq_true.mp h) i (List.mem_range.mpr ok.1)
  have full : (cells i).all (b.testBit ·) = true := List.all_eq_true.mpr hit
  simp [ok, full] at all

theorem live : ¬ Five position.black ∧ ¬ Five position.white :=
  ⟨noLine_sound (by decide +kernel), noLine_sound (by decide +kernel)⟩

theorem j9 : Free position.black position.white 129 ∧ Five (put position.black 129) :=
  ⟨by unfold Free; decide +kernel, completes_sound (i := 549) (by decide +kernel)⟩

theorem zero_exceptions : Quota 1 position.black position.white 0 :=
  .early (.finish 129 j9.1 j9.2)

#print axioms valid
#print axioms live
#print axioms zero_exceptions
end CacheReview
