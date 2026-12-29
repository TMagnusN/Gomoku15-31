import Gomoku.Rules

/-!
A second way to state the result. Black fixes a single function of the
two sets of stones before play begins. It receives neither the history
nor a countdown. White may respond with any legal move.
-/

namespace Gomoku.Rules

abbrev Strategy := Grid → Grid → Point

/-- The bound counts Black's remaining stones, including the winning move. -/
def WinsWith (f : Strategy) : Nat → Grid → Grid → Prop
  | 0, _, _ => False
  | n + 1, b, w =>
    let x := f b w
    let b' := place b x
    ¬ Five b ∧ ¬ Five w ∧ Legal b w x ∧
      (Five b' ∨ ((∃ y, Legal b' w y) ∧
        ∀ y, Legal b' w y → ¬ Five (place w y) ∧ WinsWith f n b' (place w y)))

private def Move (b w : Grid) (n : Nat) (x : Point) :=
  Legal b w x ∧ Force (2 * n) .white (place b x) w

/-- A move attaining a shortest guaranteed finish works for every
    achievable time bound on this board. -/
private def Best (b w : Grid) (x : Point) : Prop :=
  ∀ n, (∃ y, Move b w n y) → ∃ m, m ≤ n ∧ Move b w m x

private theorem minimum {p : Nat → Prop} {n : Nat} (h : p n) :
    ∃ m, p m ∧ ∀ i, p i → m ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m, m < n ∧ p m
    · obtain ⟨m, lt, hm⟩ := earlier
      exact ih m lt hm
    · exact ⟨n, h, fun i hi => Nat.le_of_not_gt (fun lt => earlier ⟨i, lt, hi⟩)⟩

private theorem exists_best (b w : Grid) : ∃ x, Best b w x := by
  by_cases possible : ∃ n x, Move b w n x
  · obtain ⟨n, h⟩ := possible
    obtain ⟨m, ⟨x, hx⟩, le⟩ := minimum (p := fun j => ∃ y, Move b w j y) h
    exact ⟨x, fun j hj => ⟨m, le j hj, hx⟩⟩
  · exact ⟨(7, 7), fun j hj => False.elim (possible ⟨j, hj⟩)⟩

private noncomputable def policy (b w : Grid) : Point := by
  classical
  exact if b (7, 7) then Classical.choose (exists_best b w) else (7, 7)

private theorem keeps_center (b w : Grid) : place b (policy b w) (7, 7) := by
  by_cases h : b (7, 7)
  · exact .inl h
  · exact .inr (by simp [policy, h])

private theorem policy_best {b w : Grid} (h : b (7, 7)) : Best b w (policy b w) := by
  rw [policy, ite_eq_left h]
  exact Classical.choose_spec (exists_best _ _)

private theorem follow {b w : Grid} {n : Nat} (hb : ¬ Five b) (hw : ¬ Five w)
    (h : ∃ m, m ≤ n ∧ Move b w m (policy b w)) : WinsWith policy (n + 1) b w := by
  induction n generalizing b w with
  | zero =>
    obtain ⟨m, le, legal, forced⟩ := h
    have : m = 0 := by omega
    subst m
    exact ⟨hb, hw, legal, .inl forced.1⟩
  | succ n ih =>
    obtain ⟨m, le, legal, forced⟩ := h
    refine ⟨hb, hw, legal, ?_⟩
    by_cases win : Five (place b (policy b w))
    · exact .inl win
    right
    cases m with
    | zero => exact False.elim (win forced.1)
    | succ m =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Force] at forced
      obtain ⟨reply, next⟩ := forced.2.resolve_left win
      refine ⟨reply, fun y hy => ?_⟩
      have turn := next y hy
      rw [Force] at turn
      have best := policy_best (w := place w y) (keeps_center b w)
      obtain ⟨j, hj, move⟩ := best m (turn.2.resolve_left win)
      exact ⟨turn.1, ih win turn.1 ⟨j, by omega, move⟩⟩

theorem strategy_of_center {n : Nat}
    (h : Force (2 * n) .white (place empty (7, 7)) empty) :
    ∃ f : Strategy, f empty empty = (7, 7) ∧ WinsWith f (n + 1) empty empty := by
  have first : policy empty empty = (7, 7) := by simp [policy, empty]
  have blank : ¬ Five empty := by
    rintro ⟨_, _, _, all⟩
    exact all 0 (by decide)
  refine ⟨policy, first, follow blank blank ⟨n, Nat.le_refl _, ?_⟩⟩
  rw [first]
  exact ⟨by simp [Legal, Inside, empty], h⟩

end Gomoku.Rules
