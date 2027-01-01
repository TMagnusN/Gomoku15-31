import Gomoku.Game

/-!
Charge one unit for a sequence of White replies that can reach the
last scheduled Black turn without a certified win on that turn.
Each such sequence buys exactly one extra Black move. A move used
by several replies has to pay separately for each of them.
-/

namespace Gomoku

abbrev Allowances := List (Nat × Nat)

namespace Allowances

def fee : Allowances → Nat → Nat
  | [], _ => 0
  | (y, c) :: rest, z => if y = z then c else fee rest z

def total : Allowances → Nat
  | [] => 0
  | (_, c) :: rest => c + total rest

theorem mem {xs : Allowances} {y : Nat} (h : fee xs y ≠ 0) :
    (y, fee xs y) ∈ xs := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons e xs ih =>
    obtain ⟨z, c⟩ := e
    by_cases eq : z = y
    · simp [fee, eq]
    · simp only [fee, ite_eq_right eq] at h ⊢
      exact .tail _ (ih h)

theorem rename (xs : Allowances) (f : Nat → Nat) :
    total (xs.map fun p => (f p.1, p.2)) = total xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp only [List.map_cons, total, ih]

end Allowances

/-- Black has n scheduled stones left. At most c histories of White's
    next n − 1 replies can require one additional Black stone. -/
inductive Quota : Nat → Nat → Nat → Nat → Prop where
  | early {n b w} (h : Wins n b w) : Quota n b w 0
  | extra {b w} (h : Wins 2 b w) : Quota 1 b w 1
  | play {n b w} (x : Nat) (fees : Allowances) (legal : Free b w x)
      (room : ∃ y, Free (put b x) w y)
      (safe : ∀ y, Free (put b x) w y → ¬ Five (put w y))
      (next : ∀ y, Free (put b x) w y →
        Quota (n + 1) (put b x) (put w y) (fees.fee y)) :
      Quota (n + 2) b w fees.total

theorem Quota.win {n b w c : Nat} (h : Quota n b w c) : Wins (n + 1) b w := by
  induction h with
  | early h => exact h.more (Nat.le_succ _)
  | extra h => exact h
  | play x fees legal room safe _ ih => exact advance legal room safe ih


/-- Generalised quota: Black has n scheduled stones left, and at most c
    histories of White's next n − 1 replies may use up to e additional
    Black stones (e = 1 is ply 33; e = 2 is ply 35). -/
inductive QuotaWith (e : Nat) : Nat → Nat → Nat → Nat → Prop where
  | early {n b w} (h : Wins n b w) : QuotaWith e n b w 0
  | extra {b w} (h : Wins (e + 1) b w) : QuotaWith e 1 b w 1
  | play {n b w} (x : Nat) (fees : Allowances) (legal : Free b w x)
      (room : ∃ y, Free (put b x) w y)
      (safe : ∀ y, Free (put b x) w y → ¬ Five (put w y))
      (next : ∀ y, Free (put b x) w y →
        QuotaWith e (n + 1) (put b x) (put w y) (fees.fee y)) :
      QuotaWith e (n + 2) b w fees.total

theorem QuotaWith.win {e n b w c : Nat} (h : QuotaWith e n b w c) : Wins (n + e) b w := by
  induction h with
  | early h => exact h.more (Nat.le_add_right _ _)
  | extra h => simpa [Nat.add_comm] using h
  | play x fees legal room safe _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using advance legal room safe ih

end Gomoku
