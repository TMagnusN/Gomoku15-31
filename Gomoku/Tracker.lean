import Gomoku.Incidence

/-!
We can use the same continuation against many different White replies.
The black stones are known exactly. For White, we keep a lower set of certain
stones, an upper set of possible stones, and a bound on each unblocked run.

The bit at offset 1200 * j in a run's column means White may have at least
j stones there. Starting at level zero, an entire set of alternative White
moves increases the count by at most one, even when several touch the run.
-/

namespace Gomoku

/-- Low 225 bits, one per cell. -/
def board : Nat := Nat.sub (bit 225) 1

theorem board_spec (x : Nat) : board.testBit x = true ↔ x < 225 := by
  change ((1 <<< 225 : Nat) - 1).testBit x = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

def Included (u v : Nat) : Prop := ∀ z, u.testBit z = true → v.testBit z = true

def OpenLine (b i : Nat) : Prop := ∀ z ∈ cells i, b.testBit z = false

/-- The invariant need only overestimate the number of white stones. -/
def Tracks (b t w : Nat) : Prop :=
  ∀ i, Valid i → OpenLine b i → ∀ j, j ≤ 4 → j ≤ (cells i).countP w.testBit →
    t.testBit (slot i + 1200 * j) = true

structure Represents (b r p t w : Nat) : Prop where
  disjoint : ∀ z, w.testBit z = true → b.testBit z = false
  certain : Included r w
  possible : Included w p
  tracks : Tracks b t w

private def levels (u : Nat) : Nat :=
  let m := Nat.land u (Nat.sub (bit 1200) 1)
  let pair := Nat.lor m (Nat.shiftLeft m 1200)
  let four := Nat.lor pair (Nat.shiftLeft pair 2400)
  Nat.lor four (Nat.shiftLeft m 4800)

/-- A black move blocks every window through that point. -/
def block (t x : Nat) : Nat := Nat.xor t (Nat.land t (levels (through x)))

/-- Add a single potential white stone to every window in the given mask. -/
def raiseRisk (t u : Nat) : Nat :=
  Nat.lor t (Nat.shiftLeft (Nat.land t (levels u)) 1200)

/-- The fifth band (four stones) must be empty before White plays. -/
def safe (t : Nat) : Bool := Nat.beq (Nat.shiftRight t 4800) 0

set_option exponentiation.threshold 1200 in
private theorem levels_spec (m s j : Nat) (hs : s < 1200) (hj : j ≤ 4) :
    (levels m).testBit (s + 1200 * j) = true ↔ m.testBit s = true := by
  let a := m &&& ((1 <<< 1200) - 1)
  let p := a ||| (a <<< 1200)
  have low (n : Nat) : a.testBit n = true ↔ m.testBit n = true ∧ n < 1200 := by
    unfold a
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  change ((p ||| (p <<< 2400)) ||| (a <<< 4800)).testBit (s + 1200 * j) = true ↔ _
  simp only [p, Nat.testBit_or, Nat.testBit_shiftLeft, low,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((⟨h, _⟩ | ⟨_, h, _⟩) | ⟨_, (⟨h, _⟩ | ⟨_, h, _⟩)⟩) | ⟨_, h, _⟩) <;>
      refine (congrArg m.testBit ?_).trans h <;> omega
  · intro h
    have hit (n : Nat) (he : n = s) : m.testBit n = true ∧ n < 1200 := he.symm ▸ ⟨h, hs⟩
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl (hit _ rfl)))
    · exact .inl (.inl (.inr ⟨by omega, hit _ (by omega)⟩))
    · exact .inl (.inr ⟨by omega, .inl (hit _ (by omega))⟩)
    · exact .inl (.inr ⟨by omega, .inr ⟨by omega, hit _ (by omega)⟩⟩)
    · exact .inr ⟨by omega, hit _ (by omega)⟩

private theorem count_put {x w : Nat} {xs : List Nat} (h : xs.Nodup) (free : w.testBit x = false) :
    xs.countP (put w x).testBit = xs.countP w.testBit + (if x ∈ xs then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨nz, nd⟩ := List.nodup_cons.mp h
    simp only [List.countP_cons, ih nd, List.mem_cons, put_spec]
    by_cases e : x = z
    · subst z
      simp [nz, free]
    · simp [e]; omega

variable {b r p t w x y u : Nat}

theorem Represents.empty : Represents 0 0 0 initialLines 0 := by
  refine ⟨by simp, fun _ h => h, fun _ h => h, ?_⟩
  intro i hi _ j _ hj
  have h : (cells i).countP (Nat.testBit 0) = 0 := List.countP_eq_zero.mpr (by simp)
  rw [h] at hj
  have : j = 0 := by omega
  subst j
  exact (initial_spec hi.1).mpr hi

theorem Represents.black (h : Represents b r p t w) (hx : Free b w x) :
    Represents (put b x) r p (block t x) w := by
  refine ⟨?_, h.certain, h.possible, ?_⟩
  · intro z hz
    rw [← Bool.not_eq_true, put_spec]
    rintro (hb | rfl)
    · exact Bool.false_ne_true ((h.disjoint z hz).symm.trans hb)
    · exact Bool.false_ne_true (hx.2.2.symm.trans hz)
  intro i hi free j hj count
  have f (z) (hz : z ∈ cells i) : b.testBit z = false ∧ x ≠ z := by
    simpa only [← Bool.not_eq_true, put_spec, not_or] using free z hz
  have mem := h.tracks i hi (fun z hz => (f z hz).1) j hj count
  have off : (levels (through x)).testBit (slot i + 1200 * j) = false := by
    rw [← Bool.not_eq_true, levels_spec _ _ _ (slot_lt hi.1) hj, through_spec hx.1 hi]
    exact fun he => (f x he).2 rfl
  change (t ^^^ (t &&& levels (through x))).testBit _ = true
  rw [Nat.testBit_xor, Nat.testBit_and, mem, off]
  rfl

private theorem Tracks.white (h : Tracks b t w) (hy : Free b w y)
    (hit : ∀ i, Valid i → y ∈ cells i → u.testBit (slot i) = true) :
    Tracks b (raiseRisk t u) (put w y) := by
  intro i hi op j hj count
  change (t ||| ((t &&& levels u) <<< 1200)).testBit _ = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  rw [count_put (cells_info hi).1 hy.2.2] at count
  by_cases old : j ≤ (cells i).countP w.testBit
  · exact .inl (h i hi op j hj old)
  right
  have mem : y ∈ cells i := by split at count <;> first | assumption | omega
  simp only [mem, ite_true] at count
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      show slot i + 1200 * j - 1200 = slot i + 1200 * (j - 1) by omega,
      Nat.testBit_and, Bool.and_eq_true, levels_spec _ _ _ (slot_lt hi.1) (by omega)]
  exact ⟨by omega, h i hi op _ (by omega) (by omega), hit i hi mem⟩

theorem Represents.white (h : Represents b r p t w) (hy : Free b w y) :
    Represents b (put r y) (put p y) (raiseRisk t (through y)) (put w y) := by
  refine ⟨?_, ?_, ?_, h.tracks.white hy (fun _ hi => (through_spec hy.1 hi).mpr)⟩
  · intro z hz
    rcases (put_spec ..).mp hz with hw | rfl
    · exact h.disjoint z hw
    · exact hy.2.1
  · intro z hz
    exact (put_spec ..).mpr (((put_spec ..).mp hz).imp_left (h.certain z))
  · intro z hz
    exact (put_spec ..).mpr (((put_spec ..).mp hz).imp_left (h.possible z))

theorem Represents.group (h : Represents b r p t w) (hy : Free b w y)
    {s : Nat} (hs : s.testBit y = true)
    (hit : ∀ i, Valid i → y ∈ cells i → u.testBit (slot i) = true) :
    Represents b r (Nat.lor p s) (raiseRisk t u) (put w y) := by
  refine ⟨(h.white hy).disjoint, ?_, ?_, h.tracks.white hy hit⟩
  · intro z hz
    exact (put_spec ..).mpr (.inl (h.certain z hz))
  · intro z hz
    change (p ||| s).testBit z = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases (put_spec ..).mp hz with hw | rfl
    · exact .inl (h.possible z hw)
    · exact .inr hs

theorem Represents.no_five (h : Represents b r p t w) (ok : safe t = true)
    (hy : Free b w y) : ¬ Five (put w y) := by
  rintro ⟨i, hi, hw⟩
  have op : OpenLine b i := fun z hz => (h.white hy).disjoint z (hw z hz)
  have count := List.countP_eq_length.mpr hw
  rw [count_put (cells_info hi).1 hy.2.2, show (cells i).length = 5 by rfl] at count
  have h4 := h.tracks i hi op 4 (by decide) (by split at count <;> omega)
  have clear : t >>> 4800 = 0 := Nat.beq_eq.mp ok
  rw [show slot i + 1200 * 4 = 4800 + slot i by omega, ← Nat.testBit_shiftRight, clear] at h4
  simp at h4

end Gomoku
