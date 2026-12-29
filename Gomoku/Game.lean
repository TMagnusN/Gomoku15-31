import Std

/-!
Freestyle Gomoku on a 15 × 15 board. The low 225 bits of each natural
record stones of one colour in row-major order. Both players win by making
at least five consecutive stones. The only legal action is to fill a vacancy.
-/

namespace Gomoku

def bit (x : Nat) : Nat := Nat.shiftLeft 1 x

def put (b x : Nat) : Nat := Nat.lor b (bit x)

def Free (b w x : Nat) : Prop :=
  x < 225 ∧ b.testBit x = false ∧ w.testBit x = false

/-- Horizontal, down-left, vertical, down-right. The low part of an
    index is the first cell of a run and the high part its direction. -/
def step (i : Nat) : Nat :=
  match i / 225 with
  | 0 => 1
  | 1 => 14
  | 2 => 15
  | _ => 16

def Valid (i : Nat) : Prop :=
  i < 900 ∧ i % 225 + 4 * step i < 225 ∧
    (i / 225 = 2 ∨ (i / 225 = 1 ∧ 4 ≤ i % 15) ∨ (i / 225 ≠ 1 ∧ i % 15 < 11))

instance (i : Nat) : Decidable (Valid i) := by unfold Valid; infer_instance

def cells (i : Nat) : List Nat :=
  let p := i % 225
  let d := step i
  [p, p + d, p + 2 * d, p + 3 * d, p + 4 * d]

theorem cells_info {i : Nat} (hi : Valid i) :
    (cells i).Nodup ∧ ∀ x ∈ cells i, x < 225 := by
  have pos : 0 < step i := by unfold step; split <;> decide
  have end_lt := hi.2.1
  simp [cells]
  omega

def Five (b : Nat) : Prop :=
  ∃ i, Valid i ∧ ∀ x ∈ cells i, b.testBit x = true

/-- Black can force a win using at most the specified number of black
    stones from a live position with Black to play. A full board with no
    five is a draw, so a nonwinning move must leave a legal White reply. -/
inductive Wins : Nat → Nat → Nat → Prop where
  | finish {k b w : Nat} (x : Nat) (legal : Free b w x) (win : Five (put b x)) :
      Wins (k + 1) b w
  | play {k b w : Nat} (x : Nat) (legal : Free b w x)
      (live : ¬ Five (put b x))
      (reply : ∃ y, Free (put b x) w y)
      (safe : ∀ y, Free (put b x) w y → ¬ Five (put w y))
      (next : ∀ y, Free (put b x) w y → Wins k (put b x) (put w y)) :
      Wins (k + 1) b w

theorem advance {k b w x : Nat} (legal : Free b w x)
    (reply : ∃ y, Free (put b x) w y)
    (safe : ∀ y, Free (put b x) w y → ¬ Five (put w y))
    (next : ∀ y, Free (put b x) w y → Wins k (put b x) (put w y)) :
    Wins (k + 1) b w := by
  by_cases h : Five (put b x)
  · exact .finish x legal h
  · exact .play x legal h reply safe next

theorem bit_spec (x y : Nat) : (bit x).testBit y = true ↔ x = y := by
  change (1 <<< x : Nat).testBit y = true ↔ x = y
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

theorem put_spec (b x y : Nat) :
    (put b x).testBit y = true ↔ b.testBit y = true ∨ x = y := by
  change (b ||| bit x).testBit y = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, bit_spec]

theorem no_single_five (x : Nat) : ¬ Gomoku.Five (bit x) := by
  rintro ⟨i, _, stones⟩
  have e := (bit_spec _ _).mp (stones (i % 225) (by simp [cells]))
  have e' := (bit_spec _ _).mp (stones (i % 225 + step i) (by simp [cells]))
  have pos : 0 < step i := by unfold step; split <;> decide
  omega

theorem Wins.more {k n b w : Nat} (h : Wins k b w) (le : k ≤ n) : Wins n b w := by
  induction h generalizing n with
  | finish x legal win =>
    cases n with
    | zero => omega
    | succ n => exact .finish x legal win
  | play x legal live reply safe _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .play x legal live reply safe (fun y hy => ih y hy (by omega))

end Gomoku
