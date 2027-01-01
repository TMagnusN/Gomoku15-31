import Gomoku.Quota
import Gomoku.Spine

/-!
The small final subtree uses the same response tables as the opening.
Each child outside an ordinary table is indexed by a single White move.
The verifier adds its cost once, even when two lines transpose.
-/

namespace Gomoku.Slant

theorem Step.keep {s : Position} {x y n c : Nat}
    (h : Step s x (bit y) (n + 1))
    (child : Quota (n + 1) (put s.black x) (put s.white y) c) :
    Quota (n + 2) s.black s.white c := by
  refine Quota.play x [(y, c)] h.legal h.room h.safe ?_
  intro z hz
  by_cases e : y = z
  · subst z
    simpa only [Allowances.fee, ↓reduceIte] using child
  · have miss : (bit y).testBit z = false := by
      rw [← Bool.not_eq_true, bit_spec]
      exact e
    simp only [Allowances.fee, ite_eq_right e]
    exact .early (h.rest z hz miss)


theorem Step.keepWith {e : Nat} {s : Position} {x y n c : Nat}
    (h : Step s x (bit y) (n + 1))
    (child : QuotaWith e (n + 1) (put s.black x) (put s.white y) c) :
    QuotaWith e (n + 2) s.black s.white c := by
  refine QuotaWith.play x [(y, c)] h.legal h.room h.safe ?_
  intro z hz
  by_cases e_eq : y = z
  · subst z
    simpa only [Allowances.fee, ↓reduceIte] using child
  · have miss : (bit y).testBit z = false := by
      rw [← Bool.not_eq_true, bit_spec]
      exact e_eq
    simp only [Allowances.fee, ite_eq_right e_eq]
    exact .early (h.rest z hz miss)

inductive Ending where
  | last (x : Nat) (answers : Plan)
  | move (x : Nat) (normal : Option Plan) (branches : List (Nat × Ending))

namespace Ending

private def union : List (Nat × Ending) → Nat
  | [] => 0
  | (y, _) :: rest => put (union rest) y

def count : Nat → Ending → Nat
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, .move _ _ xs =>
    Allowances.total (xs.map fun p => (p.1, count (n + 1) p.2))
  | _ + 2, .last .. => 0

private def ordinary (s : Position) (x k : Nat) : Option Plan → Nat
  | none => 0
  | some a => run a k (put s.black x) s.white s.white (block s.risk x)

private theorem normal_sound (s : Position) (x k : Nat) (a : Option Plan) :
    Answers k (put s.black x) s.white s.white (block s.risk x) (ordinary s x k a) := by
  cases a with
  | some a => exact run_sound a _ _ _ _ _
  | none => intro _ _ _ _ hit; simp [ordinary] at hit

def check : Nat → Position → Ending → Bool
  | 0, _, _ => false
  | 1, s, .last x a => play (run a) x 2 s.black s.white s.white s.risk
  | n + 2, s, .move x a xs =>
    ready s.black s.white x && safe (block s.risk x) &&
      room (put s.black x) s.white &&
      full (put s.black x) s.white (ordinary s x (n + 1) a ||| union xs) &&
      xs.all fun p => check (n + 1) (s.next x p.1) p.2
  | _, _, _ => false

private theorem lookup (xs : List (Nat × Ending)) (z : Nat) (f : Ending → Nat) :
    let c := Allowances.fee (xs.map fun p => (p.1, f p.2)) z
    ((union xs).testBit z = false ∧ c = 0) ∨ ∃ a, (z, a) ∈ xs ∧ c = f a := by
  induction xs with
  | nil => left; simp [union, Allowances.fee]
  | cons e xs ih =>
    obtain ⟨y, a⟩ := e
    by_cases eq : y = z
    · subst z
      exact .inr ⟨a, .head _, by simp [Allowances.fee]⟩
    simp only [List.map_cons, Allowances.fee, ite_eq_right eq]
    rcases ih with ⟨miss, zero⟩ | ⟨b, mem, cost⟩
    · left
      refine ⟨?_, zero⟩
      rw [union, ← Bool.not_eq_true, put_spec]
      simp [miss, eq]
    · exact .inr ⟨b, .tail _ mem, cost⟩

theorem sound {n : Nat} {s : Position} {a : Ending} (valid : s.Valid)
    (ok : check n s a = true) : Quota n s.black s.white (count n a) := by
  induction n using Nat.strongRecOn generalizing s a with
  | ind n ih =>
    match n, a with
    | 0, _ => cases ok
    | 1, .move .. => cases ok
    | 1, .last x p =>
      exact .extra (play_sound (run_sound p) ok valid)
    | _ + 2, .last .. => cases ok
    | k + 2, .move x p xs =>
      rw [check, Bool.and_eq_true, List.all_eq_true] at ok
      have step : Step s x (union xs) (k + 1) :=
        Step.check valid (normal_sound s x (k + 1) p) ok.1
      rw [count]
      refine Quota.play x (xs.map fun q => (q.1, count (k + 1) q.2))
        step.legal step.room step.safe ?_
      intro z hz
      rcases lookup xs z (count (k + 1)) with ⟨miss, zero⟩ | ⟨b, mem, cost⟩
      · rw [zero]
        exact .early (step.rest z hz miss)
      · rw [cost]
        exact ih (k + 1) (Nat.lt_succ_self _) (Position.extend valid step.legal hz)
          (ok.2 (z, b) mem)


def checkWith (e : Nat) : Nat → Position → Ending → Bool
  | 0, _, _ => false
  | 1, s, .last x a => play (run a) x (e + 1) s.black s.white s.white s.risk
  | n + 2, s, .move x a xs =>
    ready s.black s.white x && safe (block s.risk x) &&
      room (put s.black x) s.white &&
      full (put s.black x) s.white (ordinary s x (n + 1) a ||| union xs) &&
      xs.all fun p => checkWith e (n + 1) (s.next x p.1) p.2
  | _, _, _ => false

theorem soundWith {e n : Nat} {s : Position} {a : Ending} (valid : s.Valid)
    (ok : checkWith e n s a = true) : QuotaWith e n s.black s.white (count n a) := by
  induction n using Nat.strongRecOn generalizing s a with
  | ind n ih =>
    match n, a with
    | 0, _ => cases ok
    | 1, .move .. => cases ok
    | 1, .last x p =>
      exact .extra (play_sound (run_sound p) ok valid)
    | _ + 2, .last .. => cases ok
    | k + 2, .move x p xs =>
      rw [checkWith, Bool.and_eq_true, List.all_eq_true] at ok
      have step : Step s x (union xs) (k + 1) :=
        Step.check valid (normal_sound s x (k + 1) p) ok.1
      rw [count]
      refine QuotaWith.play x (xs.map fun q => (q.1, count (k + 1) q.2))
        step.legal step.room step.safe ?_
      intro z hz
      rcases lookup xs z (count (k + 1)) with ⟨miss, zero⟩ | ⟨b, mem, cost⟩
      · rw [zero]
        exact .early (step.rest z hz miss)
      · rw [cost]
        exact ih (k + 1) (Nat.lt_succ_self _) (Position.extend valid step.legal hz)
          (ok.2 (z, b) mem)

end Ending

end Gomoku.Slant

