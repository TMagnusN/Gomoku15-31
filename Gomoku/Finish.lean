import Gomoku.Incidence

/-!
Small checks used at every node of the strategy. The mask `p` can include
extra cells, so a single legal Black move may work for several White boards.
-/

namespace Gomoku

def ready (b p x : Nat) : Bool :=
  Nat.ble x 224 && Nat.beq (Nat.land (Nat.lor b p) (bit x)) 0

theorem ready_sound {b p w x : Nat} (h : ready b p x = true)
    (hp : ∀ z, w.testBit z = true → p.testBit z = true) : Free b w x := by
  simp only [ready, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  have clear := congrArg (fun t : Nat => t.testBit x) h.2
  change (((b ||| p) &&& bit x).testBit x) = (0 : Nat).testBit x at clear
  simp [Nat.testBit_and, Nat.testBit_or, (bit_spec x x).mpr rfl] at clear
  refine ⟨by omega, clear.1, ?_⟩
  rw [← Bool.not_eq_true]
  intro hw
  exact Bool.false_ne_true (clear.2.symm.trans (hp x hw))

/-- Four 65-bit fields. Field d contains five bits at the offsets
    0, s, 2s, 3s, 4s for a run of stride s in direction d. -/
private def shape (d : Nat) : Nat :=
  Nat.land (Nat.shiftRight
    0x8000800080008000840008001000200040200080020008002000000000000001f
    (Nat.mul d 65)) 0x1ffffffffffffffff

private def window (i : Nat) : Nat :=
  Nat.shiftLeft (shape (Nat.div i 225)) (Nat.mod i 225)

private theorem window_spec {i : Nat} (hi : i < 900) (z : Nat) :
    (window i).testBit z = true ↔ z ∈ cells i := by
  have eq : shape (i / 225) = bit 0 ||| bit (step i) ||| bit (2 * step i) |||
      bit (3 * step i) ||| bit (4 * step i) := by
    have dirs : i / 225 = 0 ∨ i / 225 = 1 ∨ i / 225 = 2 ∨ i / 225 = 3 := by omega
    rcases dirs with h | h | h | h <;> simp only [step, h] <;> decide +kernel
  change (shape (i / 225) <<< (i % 225)).testBit z = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, eq]
  simp only [Nat.testBit_or, Bool.or_eq_true, bit_spec, cells,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> intro h <;> omega

/-- A witness i is accepted only if its window is valid and all five
    cells belong to Black after placing x. -/
def completes (b x i : Nat) : Bool :=
  let flag := bit (Nat.add i (Nat.mul (Nat.div i 225) 75))
  Nat.ble i 899 && Nat.beq (Nat.land initialLines flag) flag &&
  Nat.beq (Nat.land (put b x) (window i)) (window i)

theorem completes_sound {b x i : Nat} (h : completes b x i = true) :
    Five (put b x) := by
  simp only [completes, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  have hi : i < 900 := by omega
  have pos : Nat.add i (Nat.mul (Nat.div i 225) 75) = slot i := by
    change i + i / 225 * 75 = i % 225 + i / 225 * 300
    omega
  rw [pos] at h
  have valid := congrArg (fun t : Nat => t.testBit (slot i)) h.1.2
  change (initialLines &&& bit (slot i)).testBit (slot i) = (bit (slot i)).testBit (slot i) at valid
  simp only [Nat.testBit_and, (bit_spec _ _).mpr rfl, Bool.and_true] at valid
  refine ⟨i, (initial_spec hi).mp valid, ?_⟩
  intro z hz
  have full := congrArg (fun t : Nat => t.testBit z) h.2
  change (put b x &&& window i).testBit z = (window i).testBit z at full
  simpa only [Nat.testBit_and, (window_spec hi z).mpr hz, Bool.and_true] using full

end Gomoku

