import Gomoku.Rules
import Gomoku.Quota

/-!
The statement concerns histories of White stones in ordinary coordinates.
At the last scheduled Black turn, the history so far is in the exception
list or Black can win immediately. Even an exception permits just one
more White reply and one more Black move.
-/

namespace Gomoku.Rules

abbrev History := List Point

/-- n counts Black stones, including the next one. The predicate selects
    the histories allowed an extra move. It is tested only after all
    n − 1 intervening White replies have been made. -/
def ByHistory : Nat → (History → Prop) → Grid → Grid → Prop
  | 0, _, _, _ => False
  | 1, allow, b, w =>
    Force 1 .black b w ∨ (allow [] ∧ Force 3 .black b w)
  | n + 2, allow, b, w =>
    ¬ Five w ∧ (Five b ∨
      ∃ x, Legal b w x ∧
        (Five (place b x) ∨ ((∃ y, Legal (place b x) w y) ∧
          ∀ y, Legal (place b x) w y →
            ByHistory (n + 1) (fun rest => allow (y :: rest)) (place b x) (place w y))))

/-- One strategy wins in at most n Black stones except on at most c
    specified White histories. It wins in at most n + 1 stones throughout. -/
def FewLate (n c : Nat) (b w : Grid) : Prop :=
  ∃ paths : List History, paths.length ≤ c ∧
    (∀ p ∈ paths, p.length = n - 1) ∧ ByHistory n (· ∈ paths) b w

theorem ByHistory.mono {n : Nat} {b w : Grid} {a a' : History → Prop}
    (h : ByHistory n a b w) (more : ∀ p, a p → a' p) : ByHistory n a' b w := by
  induction n using Nat.strongRecOn generalizing a a' b w with
  | ind n ih =>
    match n with
    | 0 => exact False.elim h
    | 1 =>
      rw [ByHistory] at h ⊢
      exact h.imp_right fun e => ⟨more [] e.1, e.2⟩
    | k + 2 =>
      rw [ByHistory] at h ⊢
      refine ⟨h.1, h.2.imp_right ?_⟩
      rintro ⟨x, hx, step⟩
      refine ⟨x, hx, step.imp_right fun next => ⟨next.1, fun y hy => ?_⟩⟩
      exact ih (k + 1) (Nat.lt_succ_self _) (next.2 y hy) (fun p => more (y :: p))

theorem ByHistory.on_time {k : Nat} {b w : Grid} (h : Force (2 * k + 1) .black b w)
    (allow : History → Prop) : ByHistory (k + 1) allow b w := by
  induction k generalizing b w allow with
  | zero => exact Or.inl h
  | succ k ih =>
    rw [ByHistory]
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega, Force] at h
    refine ⟨h.1, h.2.imp_right ?_⟩
    rintro ⟨x, hx, next⟩
    rw [Force] at next
    exact ⟨x, hx, next.2.imp_right fun r => ⟨r.1, fun y hy => ih (r.2 y hy) _⟩⟩

theorem FewLate.early {k : Nat} {b w : Grid} (h : Force (2 * k + 1) .black b w) :
    FewLate (k + 1) 0 b w :=
  ⟨[], Nat.le_refl _, by simp, ByHistory.on_time h _⟩

theorem FewLate.extra {b w : Grid} (h : Force 3 .black b w) : FewLate 1 1 b w :=
  ⟨[[]], Nat.le_refl _, by simp, Or.inr ⟨by simp, h⟩⟩

private theorem sum_bound (fees : Allowances) (f : Nat × Nat → List History)
    (bound : ∀ e, (f e).length ≤ e.2) : (fees.flatMap f).length ≤ fees.total := by
  induction fees with
  | nil => exact Nat.le_refl _
  | cons e _ ih =>
    rw [List.flatMap_cons, List.length_append, Allowances.total]
    exact Nat.add_le_add (bound e) ih

/-- Charge each possible White first reply separately. An unlisted reply
    pays zero. The length bound does not assume that the lists are disjoint. -/
theorem FewLate.play {n : Nat} {b w : Grid} {x : Point}
    (fees : Allowances) (hw : ¬ Five w) (hx : Legal b w x)
    (room : ∃ y, Legal (place b x) w y)
    (next : ∀ y, Legal (place b x) w y →
      FewLate (n + 1) (fees.fee (15 * y.1 + y.2)) (place b x) (place w y)) :
    FewLate (n + 2) fees.total b w := by
  let code (y : Point) := 15 * y.1 + y.2
  let label (y : Point) := (code y, fees.fee (code y))
  let belongs (e : Nat × Nat) (y : Point) := Legal (place b x) w y ∧ label y = e
  have pick (e : Nat × Nat) : ∃ paths : List History,
      paths.length ≤ e.2 ∧ (∀ p ∈ paths, p.length = n + 1) ∧
      ∀ y, belongs e y → ByHistory (n + 1) (fun p => y :: p ∈ paths)
        (place b x) (place w y) := by
    by_cases live : ∃ y, belongs e y
    · obtain ⟨y, hy, rfl⟩ := live
      obtain ⟨paths, size, lengths, plan⟩ := next y hy
      refine ⟨paths.map (y :: ·), by rw [List.length_map]; exact size, ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        simp only [List.length_cons, lengths q hq, Nat.add_sub_cancel]
      · rintro z ⟨hz, eq⟩
        have same : code z = code y := congrArg Prod.fst eq
        have iz := hz.1
        have iy := hy.1
        have : z = y := by
          simp only [code, Inside, Prod.ext_iff] at same iz iy ⊢
          omega
        subst z
        exact plan.mono fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩
    · exact ⟨[], Nat.zero_le _, by simp, fun y hy => False.elim (live ⟨y, hy⟩)⟩
  let f := fun e => Classical.choose (pick e)
  have spec := fun e => Classical.choose_spec (pick e)
  refine ⟨fees.flatMap f, sum_bound fees f (fun e => (spec e).1), ?_, ?_⟩
  · intro p hp
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hp
    exact (spec e).2.1 p he
  · rw [ByHistory]
    refine ⟨hw, .inr ⟨x, hx, .inr ⟨room, fun y hy => ?_⟩⟩⟩
    by_cases paid : fees.fee (code y) = 0
    · obtain ⟨paths, size, _, plan⟩ := next y hy
      have emptyPaths : paths = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_trans size (Nat.le_of_eq paid)))
      subst paths
      exact plan.mono fun p hp => by simp at hp
    · have entry : label y ∈ fees := Allowances.mem paid
      exact ((spec (label y)).2.2 y ⟨hy, rfl⟩).mono fun p hp =>
        List.mem_flatMap.mpr ⟨label y, entry, hp⟩

/-- Reading the exception predicate as false recovers the usual deadline.
    Regardless of the predicate, at most two extra plies are possible. -/
theorem ByHistory.force {k : Nat} {allow : History → Prop} {b w : Grid}
    (h : ByHistory (k + 1) allow b w) {extra : Nat}
    (limit : extra = 2 ∨ (extra = 0 ∧ ∀ p, ¬ allow p)) :
    Force (2 * k + 1 + extra) .black b w := by
  induction k generalizing b w allow with
  | zero =>
    rw [ByHistory] at h
    rcases limit with rfl | ⟨rfl, deny⟩
    · rcases h with now | ⟨_, later⟩
      · rw [Force] at now
        change Force 3 .black b w
        rw [Force]
        refine ⟨now.1, now.2.imp_right ?_⟩
        rintro ⟨x, hx, finish⟩
        rw [Force] at finish
        exact ⟨x, hx, finish.2, .inl finish.1⟩
      · exact later
    · exact h.resolve_right (fun h => deny [] h.1)
  | succ k ih =>
    rw [ByHistory] at h
    rw [show 2 * (k + 1) + 1 + extra = 2 * k + 1 + extra + 1 + 1 by omega, Force]
    refine ⟨h.1, h.2.imp_right ?_⟩
    rintro ⟨x, hx, step⟩
    refine ⟨x, hx, ?_⟩
    rw [Force]
    refine ⟨h.1, step.imp_right ?_⟩
    rintro ⟨room, reply⟩
    refine ⟨room, fun y hy => ih (reply y hy) ?_⟩
    exact limit.imp_right fun e => ⟨e.1, fun p => e.2 (y :: p)⟩

theorem FewLate.bound {k c : Nat} {b w : Grid} (h : FewLate (k + 1) c b w) :
    Force (2 * k + 3) .black b w := by
  obtain ⟨_, _, _, plan⟩ := h
  exact plan.force (extra := 2) (.inl rfl)

theorem no_exceptions_iff {k : Nat} {b w : Grid} :
    FewLate (k + 1) 0 b w ↔ Force (2 * k + 1) .black b w := by
  refine ⟨?_, FewLate.early⟩
  rintro ⟨paths, size, _, plan⟩
  have : paths = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
  subst paths
  exact plan.force (extra := 0) (.inr ⟨rfl, by simp⟩)


/-- Generalised version of `ByHistory` allowing `extraPlies` extra plies on
    selected exception histories (extraPlies = 2 is ply 33; extraPlies = 4 is ply 35).
    The definition of an exception history (length n − 1) is unchanged. -/
def ByHistoryWith (extraPlies : Nat) : Nat → (History → Prop) → Grid → Grid → Prop
  | 0, _, _, _ => False
  | 1, allow, b, w =>
    Force 1 .black b w ∨ (allow [] ∧ Force (1 + extraPlies) .black b w)
  | n + 2, allow, b, w =>
    ¬ Five w ∧ (Five b ∨
      ∃ x, Legal b w x ∧
        (Five (place b x) ∨ ((∃ y, Legal (place b x) w y) ∧
          ∀ y, Legal (place b x) w y →
            ByHistoryWith extraPlies (n + 1) (fun rest => allow (y :: rest)) (place b x) (place w y))))

/-- One strategy wins in at most n Black stones except on at most c
    specified White histories of length n − 1, where each exception wins
    within `extraPlies` additional plies. -/
def FewLateWith (extraPlies n c : Nat) (b w : Grid) : Prop :=
  ∃ paths : List History, paths.length ≤ c ∧
    (∀ p ∈ paths, p.length = n - 1) ∧ ByHistoryWith extraPlies n (· ∈ paths) b w

theorem ByHistoryWith.mono {extraPlies n : Nat} {b w : Grid} {a a' : History → Prop}
    (h : ByHistoryWith extraPlies n a b w) (more : ∀ p, a p → a' p) :
    ByHistoryWith extraPlies n a' b w := by
  induction n using Nat.strongRecOn generalizing a a' b w with
  | ind n ih =>
    match n with
    | 0 => exact False.elim h
    | 1 =>
      rw [ByHistoryWith] at h ⊢
      exact h.imp_right fun e => ⟨more [] e.1, e.2⟩
    | k + 2 =>
      rw [ByHistoryWith] at h ⊢
      refine ⟨h.1, h.2.imp_right ?_⟩
      rintro ⟨x, hx, step⟩
      refine ⟨x, hx, step.imp_right fun next => ⟨next.1, fun y hy => ?_⟩⟩
      exact ih (k + 1) (Nat.lt_succ_self _) (next.2 y hy) (fun p => more (y :: p))

theorem ByHistoryWith.on_time {extraPlies k : Nat} {b w : Grid}
    (h : Force (2 * k + 1) .black b w) (allow : History → Prop) :
    ByHistoryWith extraPlies (k + 1) allow b w := by
  induction k generalizing b w allow with
  | zero => exact Or.inl h
  | succ k ih =>
    rw [ByHistoryWith]
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega, Force] at h
    refine ⟨h.1, h.2.imp_right ?_⟩
    rintro ⟨x, hx, next⟩
    rw [Force] at next
    exact ⟨x, hx, next.2.imp_right fun r => ⟨r.1, fun y hy => ih (r.2 y hy) _⟩⟩

theorem FewLateWith.early {extraPlies k : Nat} {b w : Grid} (h : Force (2 * k + 1) .black b w) :
    FewLateWith extraPlies (k + 1) 0 b w :=
  ⟨[], Nat.le_refl _, by simp, ByHistoryWith.on_time h _⟩

theorem FewLateWith.extra {extraPlies : Nat} {b w : Grid} (h : Force (1 + extraPlies) .black b w) :
    FewLateWith extraPlies 1 1 b w :=
  ⟨[[]], Nat.le_refl _, by simp, Or.inr ⟨by simp, h⟩⟩

theorem FewLateWith.play {extraPlies n : Nat} {b w : Grid} {x : Point}
    (fees : Allowances) (hw : ¬ Five w) (hx : Legal b w x)
    (room : ∃ y, Legal (place b x) w y)
    (next : ∀ y, Legal (place b x) w y →
      FewLateWith extraPlies (n + 1) (fees.fee (15 * y.1 + y.2)) (place b x) (place w y)) :
    FewLateWith extraPlies (n + 2) fees.total b w := by
  let code (y : Point) := 15 * y.1 + y.2
  let label (y : Point) := (code y, fees.fee (code y))
  let belongs (e : Nat × Nat) (y : Point) := Legal (place b x) w y ∧ label y = e
  have pick (e : Nat × Nat) : ∃ paths : List History,
      paths.length ≤ e.2 ∧ (∀ p ∈ paths, p.length = n + 1) ∧
      ∀ y, belongs e y → ByHistoryWith extraPlies (n + 1) (fun p => y :: p ∈ paths)
        (place b x) (place w y) := by
    by_cases live : ∃ y, belongs e y
    · obtain ⟨y, hy, rfl⟩ := live
      obtain ⟨paths, size, lengths, plan⟩ := next y hy
      refine ⟨paths.map (y :: ·), by rw [List.length_map]; exact size, ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        simp only [List.length_cons, lengths q hq, Nat.add_sub_cancel]
      · rintro z ⟨hz, eq⟩
        have same : code z = code y := congrArg Prod.fst eq
        have iz := hz.1
        have iy := hy.1
        have : z = y := by
          simp only [code, Inside, Prod.ext_iff] at same iz iy ⊢
          omega
        subst z
        exact plan.mono fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩
    · exact ⟨[], Nat.zero_le _, by simp, fun y hy => False.elim (live ⟨y, hy⟩)⟩
  let f := fun e => Classical.choose (pick e)
  have spec := fun e => Classical.choose_spec (pick e)
  refine ⟨fees.flatMap f, sum_bound fees f (fun e => (spec e).1), ?_, ?_⟩
  · intro p hp
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hp
    exact (spec e).2.1 p he
  · rw [ByHistoryWith]
    refine ⟨hw, .inr ⟨x, hx, .inr ⟨room, fun y hy => ?_⟩⟩⟩
    by_cases paid : fees.fee (code y) = 0
    · obtain ⟨paths, size, _, plan⟩ := next y hy
      have emptyPaths : paths = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_trans size (Nat.le_of_eq paid)))
      subst paths
      exact plan.mono fun p hp => by simp at hp
    · have entry : label y ∈ fees := Allowances.mem paid
      exact ((spec (label y)).2.2 y ⟨hy, rfl⟩).mono fun p hp =>
        List.mem_flatMap.mpr ⟨label y, entry, hp⟩

private theorem force_one_le {extraPlies : Nat} {b w : Grid} (h : Force 1 .black b w) :
    Force (1 + extraPlies) .black b w := by
  cases extraPlies with
  | zero => exact h
  | succ m =>
    rw [Force] at h
    rw [show 1 + (m + 1) = (m + 1) + 1 by omega, Force]
    refine ⟨h.1, h.2.imp_right ?_⟩
    rintro ⟨x, hx, finish⟩
    rw [Force] at finish
    refine ⟨x, hx, ?_⟩
    rw [Force]
    exact ⟨finish.2, .inl finish.1⟩

theorem ByHistoryWith.force {extraPlies k : Nat} {allow : History → Prop} {b w : Grid}
    (h : ByHistoryWith extraPlies (k + 1) allow b w) :
    Force (2 * k + 1 + extraPlies) .black b w := by
  induction k generalizing b w allow with
  | zero =>
    rw [ByHistoryWith] at h
    rcases h with now | ⟨_, later⟩
    · simpa using force_one_le (extraPlies := extraPlies) now
    · simpa using later
  | succ k ih =>
    rw [ByHistoryWith] at h
    rw [show 2 * (k + 1) + 1 + extraPlies = 2 * k + 1 + extraPlies + 1 + 1 by omega, Force]
    refine ⟨h.1, h.2.imp_right ?_⟩
    rintro ⟨x, hx, step⟩
    refine ⟨x, hx, ?_⟩
    rw [Force]
    refine ⟨h.1, step.imp_right ?_⟩
    rintro ⟨room, reply⟩
    exact ⟨room, fun y hy => ih (reply y hy)⟩

theorem FewLateWith.bound {extraPlies k c : Nat} {b w : Grid}
    (h : FewLateWith extraPlies (k + 1) c b w) :
    Force (2 * k + 1 + extraPlies) .black b w := by
  obtain ⟨_, _, _, plan⟩ := h
  exact plan.force

end Gomoku.Rules
