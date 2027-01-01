import Gomoku.Quota

/-!
Every symmetry fixes the opening move at H8. Reflection in the vertical
axis and transposition generate all the symmetries needed to send a
White reply into the triangle below the main diagonal in the lower right.
-/

namespace Gomoku

/-- The representative with row offset at least its column offset, both
    measured from the centre towards the bottom right. -/
def rep (y : Nat) : Nat :=
  let r := max (y / 15 - 7) (7 - y / 15)
  let c := max (y % 15 - 7) (7 - y % 15)
  112 + 15 * max r c + min r c

namespace Opening

/-- An image may reverse the order of stones along a line. -/
private def Image (f : Nat → Nat) (i j : Nat) : Prop :=
  Valid j ∧ ((cells i).map f = cells j ∨ (cells i).map f = (cells j).reverse)

private structure Mirror where
  act : Nat → Nat
  bound : ∀ x, x < 225 → act x < 225
  selfInv : ∀ x, x < 225 → act (act x) = x
  center : act 112 = 112
  lines : ∀ i, Valid i → ∃ j, Image act i j

/-- Only bits on the board matter. There is no need to evaluate a permutation
    of an entire integer in order to transport one move. -/
private def Rel (s : Mirror) (a b : Nat) : Prop :=
  ∀ x, x < 225 → a.testBit x = b.testBit (s.act x)

variable {s : Mirror} {a b b' w w' x : Nat}

private theorem Rel.back (h : Rel s a b) : Rel s b a := by
  intro x hx
  rw [h _ (s.bound x hx), s.selfInv x hx]

private theorem Rel.place (h : Rel s a b) (hx : x < 225) :
    Rel s (put a x) (put b (s.act x)) := by
  intro z hz
  apply Bool.eq_iff_iff.mpr
  rw [put_spec, put_spec, h z hz]
  have inj : s.act x = s.act z → x = z := by
    intro e
    rw [← s.selfInv x hx, e, s.selfInv z hz]
  exact or_congr_right ⟨congrArg s.act, inj⟩

private theorem Rel.free (hb : Rel s b b') (hw : Rel s w w') (h : Free b w x) :
    Free b' w' (s.act x) :=
  ⟨s.bound x h.1, (hb x h.1).symm.trans h.2.1, (hw x h.1).symm.trans h.2.2⟩

private theorem Rel.line (h : Rel s a b) (ha : Five a) : Five b := by
  obtain ⟨i, hi, all⟩ := ha
  obtain ⟨j, hj, e⟩ := s.lines i hi
  refine ⟨j, hj, ?_⟩
  intro y hy
  have mem : y ∈ (cells i).map s.act := by
    rcases e with e | e
    · rwa [e]
    · rwa [e, List.mem_reverse]
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  exact (h x ((cells_info hi).2 _ hx)).symm.trans (all x hx)

/-- Black moves forward along the symmetry and White replies travel back
    through the same map. Both players' wins are preserved. -/
private theorem transport {n : Nat} (h : Wins n b w) (hb : Rel s b b') (hw : Rel s w w') :
    Wins n b' w' := by
  induction h generalizing b' w' with
  | finish x legal win =>
    exact .finish _ (hb.free hw legal) ((hb.place legal.1).line win)
  | play x legal _ reply safe _ ih =>
    have hbx := hb.place legal.1
    apply advance (hb.free hw legal)
    · obtain ⟨y, hy⟩ := reply
      exact ⟨_, hbx.free hw hy⟩
    · intro y hy win
      exact safe _ (hbx.back.free hw.back hy) ((hw.back.place hy.1).line win)
    · intro y hy
      exact ih _ (hbx.back.free hw.back hy) hbx (hw.back.place hy.1).back

private theorem zero_put (x : Nat) : put 0 x = bit x :=
  Nat.zero_or _

private theorem on_singleton (s : Mirror) (hx : x < 225) :
    Rel s (bit x) (bit (s.act x)) := by
  have empty : Rel s 0 0 := by intro z _; simp
  simpa only [zero_put] using empty.place hx

private def Won (k y : Nat) := Wins k (bit 112) (bit y)

private theorem pull (s : Mirror) {k : Nat} (hx : x < 225) (h : Won k (s.act x)) :
    Won k x := by
  have center : Rel s (bit 112) (bit 112) := by
    simpa only [s.center] using (on_singleton (x := 112) s (by decide))
  exact transport h center (on_singleton s hx).back

/- The four index blocks have size 225. Horizontal lines reverse under
   reflection and down-left lines reverse under transposition. We verify
   the proposed image of every legal start and direction in the kernel. -/
private instance (f : Nat → Nat) (i j : Nat) : Decidable (Image f i j) := by
  unfold Image
  infer_instance

private def checks (f index : Nat → Nat) : Bool :=
  (List.range 900).all fun i => decide (Valid i → Image f i (index i))

private theorem maps_of_check {f index : Nat → Nat} (ok : checks f index = true) :
    ∀ i, Valid i → ∃ j, Image f i j := by
  intro i h
  have good : Valid i → Image f i (index i) :=
    of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr h.1))
  exact ⟨index i, good h⟩

private def flipCol (x : Nat) : Nat := 15 * (x / 15) + (14 - x % 15)

private def swapRC (x : Nat) : Nat := 15 * (x % 15) + x / 15

private def flipIndex (i : Nat) : Nat :=
  let p := flipCol (i % 225)
  match i / 225 with
  | 0 => p - 4
  | 1 => 675 + p
  | 2 => 450 + p
  | _ => 225 + p

private def swapIndex (i : Nat) : Nat :=
  let p := swapRC (i % 225)
  match i / 225 with
  | 0 => 450 + p
  | 1 => 225 + (p - 56)
  | 2 => p
  | _ => 675 + p

private def reflect : Mirror where
  act := flipCol
  bound := by intro x hx; unfold flipCol; omega
  selfInv := by intro x hx; unfold flipCol; omega
  center := rfl
  lines := maps_of_check (index := flipIndex) (by decide +kernel)

private def transpose : Mirror where
  act := swapRC
  bound := by intro x hx; unfold swapRC; omega
  selfInv := by intro x hx; unfold swapRC; omega
  center := rfl
  lines := maps_of_check (index := swapIndex) (by decide +kernel)

private def offset (a : Nat) : Nat := max (a - 7) (7 - a)

private theorem canonical {k r c : Nat} (hr : r < 15) (hc : c < 15)
    (win : Won k (112 + 15 * max (offset r) (offset c) + min (offset r) (offset c))) :
    Won k (15 * r + c) := by
  have column {a b : Nat} (ha : a < 15) (hb : b < 15) :
      Won k (15 * a + (7 + offset b)) → Won k (15 * a + b) := by
    intro h
    by_cases e : 7 ≤ b
    · rwa [show 15 * a + b = 15 * a + (7 + offset b) by unfold offset; omega]
    apply pull reflect (by omega)
    change Won k (flipCol (15 * a + b))
    rwa [show flipCol (15 * a + b) = 15 * a + (7 + offset b) by unfold flipCol offset; omega]
  have swap {a b : Nat} (ha : a < 15) (hb : b < 15) :
      Won k (15 * b + a) → Won k (15 * a + b) := by
    intro h
    apply pull transpose (by omega)
    change Won k (swapRC (15 * a + b))
    rwa [show swapRC (15 * a + b) = 15 * b + a by unfold swapRC; omega]
  have hc' : 7 + offset c < 15 := by unfold offset; omega
  have hr' : 7 + offset r < 15 := by unfold offset; omega
  apply column hr hc
  apply swap hr hc'
  apply column hc' hr
  by_cases e : offset r ≤ offset c
  · exact Eq.mp (congrArg (Won k) (by omega)) win
  · apply swap hc' hr'
    exact Eq.mp (congrArg (Won k) (by omega)) win

private theorem from_rep {k y : Nat} (hy : y < 225) (h : Won k (rep y)) : Won k y := by
  have h' := canonical (r := y / 15) (c := y % 15) (k := k) (by omega) (by omega) h
  rwa [show 15 * (y / 15) + y % 15 = y by omega] at h'

/-- Relabeling an off-board number leaves it outside the board. -/
private def Mirror.label (s : Mirror) (y : Nat) : Nat :=
  if y < 225 then s.act y else y

private theorem label_fee (s : Mirror) (fees : Allowances) {y : Nat} (hy : y < 225) :
    Allowances.fee (fees.map fun q => (s.label q.1, q.2)) y =
      Allowances.fee fees (s.act y) := by
  induction fees with
  | nil => rfl
  | cons p fees ih =>
    obtain ⟨z, c⟩ := p
    have iff : s.label z = y ↔ z = s.act y := by
      constructor
      · intro he
        by_cases hz : z < 225
        · rw [Mirror.label, ite_eq_left hz] at he
          rw [← he, s.selfInv z hz]
        · rw [Mirror.label, ite_eq_right hz] at he
          exact False.elim (hz (he.symm ▸ hy))
      · rintro rfl
        rw [Mirror.label, ite_eq_left (s.bound y hy), s.selfInv y hy]
    simp only [List.map_cons, Allowances.fee, iff, ih]

private theorem transport_quota {n c : Nat} (h : Quota n b w c)
    (hb : Rel s b b') (hw : Rel s w w') : Quota n b' w' c := by
  induction h generalizing b' w' with
  | early h => exact .early (transport h hb hw)
  | extra h => exact .extra (transport h hb hw)
  | play x fees legal room safe _ ih =>
    have hbx := hb.place legal.1
    rw [← Allowances.rename fees s.label]
    refine Quota.play _ _ (hb.free hw legal) ?_ ?_ ?_
    · obtain ⟨y, hy⟩ := room
      exact ⟨_, hbx.free hw hy⟩
    · intro y hy win
      exact safe _ (hbx.back.free hw.back hy) ((hw.back.place hy.1).line win)
    · intro y hy
      rw [label_fee s fees hy.1]
      exact ih _ (hbx.back.free hw.back hy) hbx (hw.back.place hy.1).back

private theorem pull_quota (s : Mirror) {n c : Nat} (hx : x < 225)
    (h : Quota n (bit 112) (bit (s.act x)) c) : Quota n (bit 112) (bit x) c := by
  have center : Rel s (bit 112) (bit 112) := by
    simpa only [s.center] using (on_singleton (x := 112) s (by decide))
  exact transport_quota h center (on_singleton s hx).back

/-- Each diagonal neighbour has the same bound on late sequences. -/
theorem diagonal {n c y : Nat} (h : Quota n (bit 112) (bit 128) c)
    (hy : y = 96 ∨ y = 98 ∨ y = 126 ∨ y = 128) :
    Quota n (bit 112) (bit y) c := by
  have sw : Quota n (bit 112) (bit 126) c := pull_quota reflect (by decide) h
  have ne : Quota n (bit 112) (bit 98) c := pull_quota transpose (by decide) sw
  have nw : Quota n (bit 112) (bit 96) c := pull_quota reflect (by decide) ne
  rcases hy with rfl | rfl | rfl | rfl <;> assumption


private theorem transport_quotaWith {e n c : Nat} (h : QuotaWith e n b w c)
    (hb : Rel s b b') (hw : Rel s w w') : QuotaWith e n b' w' c := by
  induction h generalizing b' w' with
  | early h => exact .early (transport h hb hw)
  | extra h => exact .extra (transport h hb hw)
  | play x fees legal room safe _ ih =>
    have hbx := hb.place legal.1
    rw [← Allowances.rename fees s.label]
    refine QuotaWith.play _ _ (hb.free hw legal) ?_ ?_ ?_
    · obtain ⟨y, hy⟩ := room
      exact ⟨_, hbx.free hw hy⟩
    · intro y hy win
      exact safe _ (hbx.back.free hw.back hy) ((hw.back.place hy.1).line win)
    · intro y hy
      rw [label_fee s fees hy.1]
      exact ih _ (hbx.back.free hw.back hy) hbx (hw.back.place hy.1).back

private theorem pull_quotaWith (s : Mirror) {e n c : Nat} (hx : x < 225)
    (h : QuotaWith e n (bit 112) (bit (s.act x)) c) : QuotaWith e n (bit 112) (bit x) c := by
  have center : Rel s (bit 112) (bit 112) := by
    simpa only [s.center] using (on_singleton (x := 112) s (by decide))
  exact transport_quotaWith h center (on_singleton s hx).back

/-- Each diagonal neighbour has the same generalised bound on late sequences. -/
theorem diagonalWith {e n c y : Nat} (h : QuotaWith e n (bit 112) (bit 128) c)
    (hy : y = 96 ∨ y = 98 ∨ y = 126 ∨ y = 128) :
    QuotaWith e n (bit 112) (bit y) c := by
  have sw : QuotaWith e n (bit 112) (bit 126) c := pull_quotaWith reflect (by decide) h
  have ne : QuotaWith e n (bit 112) (bit 98) c := pull_quotaWith transpose (by decide) sw
  have nw : QuotaWith e n (bit 112) (bit 96) c := pull_quotaWith reflect (by decide) ne
  rcases hy with rfl | rfl | rfl | rfl <;> assumption

end Opening

/-- Move a strategy from a representative back to an actual first reply. -/
theorem win_of_rep {k y : Nat} (hy : y < 225) (h : Wins k (bit 112) (bit (rep y))) :
    Wins k (bit 112) (bit y) :=
  Opening.from_rep hy h

/-- Playing the centre suffices if Black wins against every representative. -/
theorem center_win {k : Nat}
    (h : ∀ y, y < 225 → y ≠ 112 → Wins k (bit 112) (bit (rep y))) :
    Wins (k + 1) 0 0 := by
  apply advance (x := 112) (by simp [Free])
  · exact ⟨0, by unfold Free; decide⟩
  · intro y _
    rw [Opening.zero_put]
    exact no_single_five y
  · intro y hy
    rw [Opening.zero_put] at hy
    rw [Opening.zero_put, Opening.zero_put]
    have ne : y ≠ 112 := by
      intro e
      have := (bit_spec _ _).mpr e.symm
      exact Bool.noConfusion (this.symm.trans hy.2.1)
    exact win_of_rep hy.1 (h y hy.1 ne)

/-- The rows of the triangle have lengths 2 through 8. -/
theorem center_win_triangle {k : Nat}
    (h : ∀ r c, 1 ≤ r → r ≤ 7 → c ≤ r → Wins k (bit 112) (bit (112 + 15 * r + c))) :
    Wins (k + 1) 0 0 := by
  apply center_win
  intro y hy ne
  unfold rep
  apply h <;> omega

end Gomoku
