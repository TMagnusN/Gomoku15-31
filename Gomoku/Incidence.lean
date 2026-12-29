import Gomoku.Game

/-!
Each direction gets a block of 300 bits. The 75 unused positions between
blocks keep a translated five-cell window from touching a different block.
-/

namespace Gomoku

def slot (i : Nat) : Nat := i % 225 + i / 225 * 300

theorem slot_lt {i : Nat} (hi : i < 900) : slot i < 1200 := by
  unfold slot
  omega

/-- One bit for each of the 572 valid windows on the empty board. -/
def initialLines : Nat :=
  0x1ffc3ff87ff0ffe1ffc3ff87ff0ffe1ffc3ff87ff0000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000001ffc3ff87ff0ffe1ffc3ff87ff0ffe1ffc3ff87ff000000000000000000001ffc3ff87ff0ffe1ffc3ff87ff0ffe1ffc3ff87ff0ffe1ffc3ff87ff

theorem initial_spec {i : Nat} (hi : i < 900) :
    initialLines.testBit (slot i) = true ↔ Valid i := by
  have all : ∀ j : Fin 900, initialLines.testBit (slot j.val) = true ↔ Valid j.val := by
    decide +kernel
  exact all ⟨i, hi⟩

/-- For each direction, the five possible offsets from a cell back to
    the beginning of a window. The translation by 64 keeps them nonnegative. -/
def rays : Nat :=
  0x1000100010001000100000000000000000000000000000000000000000000000000000000001000200040008001000000000000000000000000000000000000000000000000000000000001000400100040010000000000000000000000000000000000000000000000000000000000001f000000000000000

private theorem rays_eq :
    rays = (bit 64 ||| bit 63 ||| bit 62 ||| bit 61 ||| bit 60) |||
      (bit 364 ||| bit 350 ||| bit 336 ||| bit 322 ||| bit 308) |||
      (bit 664 ||| bit 649 ||| bit 634 ||| bit 619 ||| bit 604) |||
      (bit 964 ||| bit 948 ||| bit 932 ||| bit 916 ||| bit 900) := by
  decide +kernel

def through (x : Nat) : Nat := Nat.shiftRight (Nat.shiftLeft rays x) 64

theorem through_spec {x i : Nat} (hx : x < 225) (hi : Valid i) :
    (through x).testBit (slot i) = true ↔ x ∈ cells i := by
  have limit := hi.1
  change ((rays <<< x) >>> 64).testBit (slot i) = true ↔ _
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, rays_eq]
  simp only [slot, cells, Nat.testBit_or, Bool.or_eq_true, bit_spec,
    List.mem_cons, List.not_mem_nil, or_false]
  have dirs : i / 225 = 0 ∨ i / 225 = 1 ∨ i / 225 = 2 ∨ i / 225 = 3 := by omega
  rcases dirs with h | h | h | h <;> simp only [step, h] <;> constructor <;> intro he <;> omega

end Gomoku
