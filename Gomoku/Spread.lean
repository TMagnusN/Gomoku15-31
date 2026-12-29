import Gomoku.Incidence

namespace Gomoku

/-- A bit at position `p` detects a stone at one of the five offsets
    `p + k*d`. The checker supplies the doubled and quadrupled strides. -/
private def scan (s d twice four : Nat) : Nat :=
  let pair := Nat.lor s (Nat.shiftRight s d)
  let quad := Nat.lor pair (Nat.shiftRight pair twice)
  Nat.lor quad (Nat.shiftRight s four)

/-- Windows touched by a set of possible replies. Only bits corresponding
    to valid windows are used. Each direction occupies a separate block. -/
def spread (s : Nat) : Nat :=
  Nat.lor (Nat.lor (scan s 1 2 4) (Nat.shiftLeft (scan s 14 28 56) 300))
    (Nat.lor (Nat.shiftLeft (scan s 15 30 60) 600) (Nat.shiftLeft (scan s 16 32 64) 900))

private theorem scan_hits {s i x : Nat} (hx : x ∈ cells i) (hs : s.testBit x = true) :
    (scan s (step i) (2 * step i) (4 * step i)).testBit (i % 225) = true := by
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hx
  generalize step i = d at *
  generalize i % 225 = p at *
  change (((s ||| s >>> d) ||| (s ||| s >>> d) >>> (2*d)) |||
    s >>> (4*d)).testBit p = true
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact .inl (.inl (.inl hs))
  · exact .inl (.inl (.inr (by rwa [Nat.add_comm])))
  · exact .inl (.inr (.inl (by rwa [Nat.add_comm])))
  · exact .inl (.inr (.inr (by rwa [show d + (2*d + p) = p + 3*d by omega])))
  · exact .inr (by rwa [Nat.add_comm])

theorem spread_spec {s i x : Nat} (hi : Valid i) (hx : x ∈ cells i)
    (hs : s.testBit x = true) : (spread s).testBit (slot i) = true := by
  have hit := scan_hits hx hs
  have limit := hi.1
  have dirs : i / 225 = 0 ∨ i / 225 = 1 ∨ i / 225 = 2 ∨ i / 225 = 3 := by omega
  change ((scan s 1 2 4 ||| scan s 14 28 56 <<< 300) |||
    (scan s 15 30 60 <<< 600 ||| scan s 16 32 64 <<< 900)).testBit (slot i) = true
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, slot]
  rcases dirs with h | h | h | h <;> simp only [step, h] at hit ⊢
  · exact .inl (.inl hit)
  · exact .inl (.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact hit⟩)
  · exact .inr (.inl ⟨by omega, by rw [Nat.add_sub_cancel]; exact hit⟩)
  · exact .inr (.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact hit⟩)

end Gomoku
