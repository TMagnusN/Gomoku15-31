import Gomoku.Exceptions
import Gomoku.Game

/-!
Transfer a bounded strategy on bit sets to the ordinary game in board
coordinates, including the case where the winning move uses the last ply.
-/

namespace Gomoku.Rules

private def index (p : Point) := 15 * p.1 + p.2
private def read (n : Nat) : Grid := fun p => Inside p ∧ n.testBit (index p) = true

private theorem blank : read 0 = empty := by funext p; simp [read, empty]

private theorem decode {x : Nat} (hx : x < 225) : ∃ p, Inside p ∧ index p = x := by
  exact ⟨(x / 15, x % 15), by simp only [Inside, index]; omega⟩

private theorem legal_iff (b w : Nat) (p : Point) :
    Legal (read b) (read w) p ↔ Inside p ∧ Free b w (index p) := by
  by_cases h : Inside p
  · have hi : index p < 225 := by unfold Inside at h; unfold index; omega
    simp [Legal, read, Free, h, hi]
  · simp [Legal, h]

private theorem place_read (b : Nat) {p : Point} (hp : Inside p) :
    place (read b) p = read (put b (index p)) := by
  funext q
  apply propext
  by_cases hq : Inside q
  · have eq : index p = index q ↔ p = q := by
      unfold Inside at hp hq
      simp only [index, Prod.ext_iff]
      omega
    simp only [place, read, hq, true_and, put_spec, eq]
  · have ne : p ≠ q := by rintro rfl; contradiction
    simp [place, read, hq, ne]

private def tag : Direction → Nat
  | .right => 0
  | .downLeft => 1
  | .down => 2
  | .downRight => 3

private def window (p : Point) (d : Direction) := 225 * tag d + index p

private theorem decode_window {i : Nat} (hi : i < 900) :
    ∃ p d, Inside p ∧ window p d = i := by
  obtain ⟨p, hp, he⟩ := decode (Nat.mod_lt i (by decide : 0 < 225))
  have hd : ∃ d, tag d = i / 225 := by
    have : i / 225 = 0 ∨ i / 225 = 1 ∨ i / 225 = 2 ∨ i / 225 = 3 := by omega
    rcases this with h | h | h | h
    · exact ⟨.right, h.symm⟩
    · exact ⟨.downLeft, h.symm⟩
    · exact ⟨.down, h.symm⟩
    · exact ⟨.downRight, h.symm⟩
  obtain ⟨d, hd⟩ := hd
  exact ⟨p, d, hp, by rw [window, hd, he, Nat.div_add_mod]⟩

private theorem geometry {p : Point} (d : Direction) (hp : Inside p) :
    Valid (window p d) ↔ Fits p d := by
  have ht : window p d / 225 = tag d := by
    unfold window index; unfold Inside at hp; omega
  unfold Inside at hp
  unfold Valid step
  rw [ht]
  cases d <;> simp [window, tag, index, Fits] <;> omega

private theorem start_inside {p : Point} {d : Direction} (h : Fits p d) : Inside p := by
  cases d <;> simp only [Fits, Inside] at * <;> omega

private theorem along_index {p : Point} {d : Direction} (h : Fits p d) {j : Nat} (hj : j < 5) :
    Inside (along p d j) ∧
    index (along p d j) = window p d % 225 + j * step (window p d) := by
  have hp := start_inside h
  have ht : window p d / 225 = tag d := by
    unfold window index; unfold Inside at hp; omega
  unfold step
  rw [ht]
  cases d <;> simp only [Fits, along, Inside, window, tag, index] at * <;> omega

private theorem run_iff {b : Nat} {p : Point} {d : Direction} (h : Fits p d) :
    (∀ x ∈ cells (window p d), b.testBit x = true) ↔
    ∀ j : Nat, j < 5 → read b (along p d j) := by
  constructor
  · intro stones j hj
    refine ⟨(along_index h hj).1, ?_⟩
    rw [(along_index h hj).2]
    apply stones
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [cells]
  · intro stones x hx
    have aux (j : Nat) (hj : j < 5) :
        b.testBit (window p d % 225 + j * step (window p d)) = true := by
      rw [← (along_index h hj).2]
      exact (stones j hj).2
    simp [cells] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simpa using aux 0 (by decide)
    · simpa using aux 1 (by decide)
    · exact aux 2 (by decide)
    · exact aux 3 (by decide)
    · exact aux 4 (by decide)

private theorem five_iff (b : Nat) : Gomoku.Five b ↔ Five (read b) := by
  constructor
  · rintro ⟨i, valid, stones⟩
    obtain ⟨p, d, hp, rfl⟩ := decode_window valid.1
    have h := (geometry d hp).mp valid
    exact ⟨p, d, h, (run_iff h).mp stones⟩
  · rintro ⟨p, d, h, stones⟩
    exact ⟨window p d, (geometry d (start_inside h)).mpr h, (run_iff h).mpr stones⟩

private theorem already_won {b w : Grid} (hb : Five b) (hw : ¬ Five w) (d : Nat) :
    Force d .white b w := by
  cases d with
  | zero => exact ⟨hb, hw⟩
  | succ _ => exact ⟨hw, .inl hb⟩

private theorem lift_win {k b w d : Nat} (h : Wins k b w) (safe : ¬ Gomoku.Five w)
    (budget : 2 * k ≤ d + 1) : Force d .black (read b) (read w) := by
  induction h generalizing d with
  | @finish k b w x legal win =>
    obtain ⟨p, hp, rfl⟩ := decode legal.1
    have hw := mt (five_iff w).mpr safe
    cases d with
    | zero => omega
    | succ d =>
      rw [Force]
      refine ⟨hw, .inr ⟨p, (legal_iff b w p).mpr ⟨hp, legal⟩, ?_⟩⟩
      rw [place_read b hp]
      exact already_won ((five_iff _).mp win) hw d
  | @play k b w x legal _ reply safe' next ih =>
    have hk : 0 < k := by
      obtain ⟨y, hy⟩ := reply
      cases next y hy <;> omega
    obtain ⟨p, hp, rfl⟩ := decode legal.1
    have hw := mt (five_iff w).mpr safe
    match d with
    | 0 | 1 => omega
    | d + 2 =>
      rw [Force]
      refine ⟨hw, .inr ⟨p, (legal_iff b w p).mpr ⟨hp, legal⟩, ?_⟩⟩
      rw [place_read b hp, Force]
      refine ⟨hw, .inr ⟨?_, ?_⟩⟩
      · obtain ⟨y, hy⟩ := reply
        obtain ⟨q, hq, rfl⟩ := decode hy.1
        exact ⟨q, (legal_iff _ _ q).mpr ⟨hq, hy⟩⟩
      · intro q hq
        obtain ⟨hq, hy⟩ := (legal_iff _ _ q).mp hq
        rw [place_read w hq]
        exact ih _ hy (safe' _ hy) (by omega)

/-- The final Black stone costs one move and each preceding Black stone
    costs two, including the intervening White reply. -/
theorem from_empty {k d : Nat} (h : Wins (k + 1) 0 0) (budget : 2 * k + 1 ≤ d) :
    Force d .black empty empty := by
  have noFive : ¬ Gomoku.Five 0 := by
    rintro ⟨i, _, stones⟩
    have := stones (i % 225) (by simp [cells])
    simp at this
  rw [← blank]
  exact lift_win h noFive (by omega)

private theorem after_one (x y : Nat) : Free (bit x) 0 y ↔ y < 225 ∧ y ≠ x := by
  simp [Free, ← Bool.not_eq_true, bit_spec, ne_comm]

private theorem single_read {p : Point} (h : Inside p) :
    read (bit (index p)) = place empty p := by
  have e : put 0 (index p) = bit (index p) := Nat.zero_or _
  rw [← e, ← place_read 0 h, blank]

/-- Translate a strategy from the board after the first two moves. -/
theorem from_reply {k d : Nat} {p : Point} (hp : Inside p)
    (h : Wins k (bit 112) (bit (15 * p.1 + p.2))) (budget : 2 * k ≤ d + 1) :
    Force d .black (place empty (7, 7)) (place empty p) := by
  rw [← single_read (p := (7, 7)) (by simp [Inside]), ← single_read hp]
  exact lift_win h (no_single_five _) budget

/-- Translate strategies after all legal first replies, keeping the
    opening stone fixed. The budget excludes that opening stone. -/
theorem from_opening {x k d : Nat} (hx : x < 225)
    (h : ∀ y, y < 225 → y ≠ x → Wins k (bit x) (bit y)) (budget : 2 * k ≤ d) :
    Force d .white (place empty (x / 15, x % 15)) empty := by
  have hp : Inside (x / 15, x % 15) := by simp only [Inside]; omega
  have he : index (x / 15, x % 15) = x := by simp only [index]; omega
  have put_empty (z : Nat) : put 0 z = bit z := by
    change 0 ||| bit z = bit z
    simp
  rw [← blank, place_read 0 hp, he, put_empty]
  have other : ∃ y, y < 225 ∧ y ≠ x := by
    by_cases h0 : x = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  obtain ⟨y, hy, hne⟩ := other
  cases d with
  | zero => cases h y hy hne <;> omega
  | succ d =>
    rw [Force]
    refine ⟨?_, .inr ⟨?_, ?_⟩⟩
    · rw [blank]
      rintro ⟨_, _, _, stones⟩
      exact stones 0 (by decide)
    · obtain ⟨q, hq, rfl⟩ := decode hy
      exact ⟨q, (legal_iff _ _ _).mpr ⟨hq, (after_one _ _).mpr ⟨hy, hne⟩⟩⟩
    · intro p legal
      obtain ⟨hp, free⟩ := (legal_iff _ _ _).mp legal
      obtain ⟨lt, ne⟩ := (after_one _ _).mp free
      rw [place_read 0 hp, put_empty]
      exact lift_win (h _ lt ne) (no_single_five _) budget

/-- The middle intersection of the board, H8, is (7,7) in zero-based coordinates. -/
theorem from_center {k d : Nat}
    (h : ∀ y, y < 225 → y ≠ 112 → Wins k (bit 112) (bit y)) (budget : 2 * k ≤ d) :
    Force d .white (place empty (7, 7)) empty :=
  from_opening (x := 112) (by decide) h budget

/-- Lift the bound on White histories to the coordinate rules. -/
private theorem lift_quota {n b w c : Nat} (h : Quota n b w c)
    (safe : ¬ Gomoku.Five w) : FewLate n c (read b) (read w) := by
  induction h with
  | @early n b w win =>
    cases n with
    | zero => cases win
    | succ k =>
      exact FewLate.early (lift_win win safe (by omega))
  | extra win =>
    exact FewLate.extra (lift_win win safe (by decide))
  | @play n b w x fees legal room quiet _ ih =>
    obtain ⟨p, hp, rfl⟩ := decode legal.1
    have free := (legal_iff b w p).mpr ⟨hp, legal⟩
    refine FewLate.play fees (mt (five_iff w).mpr safe) free ?_ ?_
    · obtain ⟨y, hy⟩ := room
      obtain ⟨q, hq, rfl⟩ := decode hy.1
      rw [place_read b hp]
      exact ⟨q, (legal_iff _ _ _).mpr ⟨hq, hy⟩⟩
    · intro q hq
      rw [place_read b hp] at hq ⊢
      obtain ⟨hq, hy⟩ := (legal_iff _ _ _).mp hq
      rw [place_read w hq]
      exact ih _ hy (quiet _ hy)

theorem histories_from_empty {k c : Nat} (h : Quota k 0 0 c) : FewLate k c empty empty := by
  have noFive : ¬ Gomoku.Five 0 := by
    rintro ⟨i, _, stones⟩
    have := stones (i % 225) (by simp [cells])
    simp at this
  rw [← blank]
  exact lift_quota h noFive


private theorem lift_quotaWith {e n b w c : Nat} (h : QuotaWith e n b w c)
    (safe : ¬ Gomoku.Five w) : FewLateWith (2 * e) n c (read b) (read w) := by
  induction h with
  | @early n b w win =>
    cases n with
    | zero => cases win
    | succ k =>
      exact FewLateWith.early (lift_win win safe (by omega))
  | extra win =>
    exact FewLateWith.extra (lift_win win safe (by omega))
  | @play n b w x fees legal room quiet _ ih =>
    obtain ⟨p, hp, rfl⟩ := decode legal.1
    have free := (legal_iff b w p).mpr ⟨hp, legal⟩
    refine FewLateWith.play fees (mt (five_iff w).mpr safe) free ?_ ?_
    · obtain ⟨y, hy⟩ := room
      obtain ⟨q, hq, rfl⟩ := decode hy.1
      rw [place_read b hp]
      exact ⟨q, (legal_iff _ _ _).mpr ⟨hq, hy⟩⟩
    · intro q hq
      rw [place_read b hp] at hq ⊢
      obtain ⟨hq, hy⟩ := (legal_iff _ _ _).mp hq
      rw [place_read w hq]
      exact ih _ hy (quiet _ hy)

theorem histories_from_empty_with {e k c : Nat} (h : QuotaWith e k 0 0 c) :
    FewLateWith (2 * e) k c empty empty := by
  have noFive : ¬ Gomoku.Five 0 := by
    rintro ⟨i, _, stones⟩
    have := stones (i % 225) (by simp [cells])
    simp at this
  rw [← blank]
  exact lift_quotaWith h noFive

end Gomoku.Rules
