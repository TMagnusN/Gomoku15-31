import Gomoku.Certificate

/-!
Expose a line of play inside a certificate. At each Black turn, the mask
must cover every legal White reply except those explicitly set aside.
The move budget may change when the line deviates.
-/

namespace Gomoku.Slant

structure Position where
  black : Nat
  white : Nat
  risk : Nat

namespace Position

def start : Position := ⟨0, 0, initialLines⟩

def next (s : Position) (x y : Nat) : Position :=
  ⟨put s.black x, put s.white y, raiseRisk (block s.risk x) (through y)⟩

def Valid (s : Position) := Represents s.black s.white s.white s.risk s.white

def Win (s : Position) (n : Nat) := Wins n s.black s.white

theorem start_valid : start.Valid := Represents.empty

theorem extend {s : Position} (h : s.Valid) {x y : Nat}
    (hx : Free s.black s.white x) (hy : Free (put s.black x) s.white y) :
    (s.next x y).Valid :=
  (Represents.black h hx).white hy

end Position

/-- After Black plays x, every reply except one in the given mask
    leaves a win using at most k further Black moves. -/
structure Step (s : Position) (x except k : Nat) : Prop where
  valid : s.Valid
  legal : Free s.black s.white x
  room : ∃ y, Free (put s.black x) s.white y
  safe : ∀ y, Free (put s.black x) s.white y → ¬ Five (put s.white y)
  rest : ∀ y, Free (put s.black x) s.white y → except.testBit y = false → (s.next x y).Win k

namespace Step

variable {s : Position} {x y k m except n : Nat}

theorem check (h : s.Valid)
    (verified : Answers k (put s.black x) s.white s.white (block s.risk x) m)
    (ok : (ready s.black s.white x && Gomoku.safe (block s.risk x) &&
           Gomoku.room (put s.black x) s.white &&
           full (put s.black x) s.white (m ||| except)) = true) :
    Step s x except k := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨free, quiet⟩, vacancy⟩, coverage⟩ := ok
  have hx := ready_sound free (Represents.possible h)
  have hb := Represents.black h hx
  refine ⟨h, hx, room_sound vacancy hb, fun _ => hb.no_five quiet, ?_⟩
  intro z hz outside
  have hit := full_sound coverage hb hz
  rw [Nat.testBit_or, outside, Bool.or_false] at hit
  exact verified _ hb z hz hit

theorem next (h : Step s x (bit y) k)
    (ok : ready (put s.black x) s.white y = true) :
    (s.next x y).Valid :=
  Position.extend h.valid h.legal (ready_sound ok fun _ hz => hz)

theorem use (h : Step s x except k) (le : k ≤ n)
    (other : ∀ z, Free (put s.black x) s.white z → except.testBit z = true →
       (s.next x z).Win n) : s.Win (n + 1) := by
  refine advance h.legal h.room h.safe ?_
  intro z hz
  cases hit : except.testBit z with
  | true => exact other z hz hit
  | false => exact Wins.more (h.rest z hz hit) le

theorem join (h : Step s x (bit y) k) (line : (s.next x y).Win n)
    (le : k ≤ n) : s.Win (n + 1) := by
  apply h.use le
  intro z _ hit
  obtain rfl := (bit_spec y z).mp hit
  exact line

theorem finish (h : Step s x 0 k) : s.Win (k + 1) :=
  h.use (Nat.le_refl _) fun z _ hit => by simp at hit

end Step

/-- Every departure from this line has at most k Black moves left,
    measured from the current board. Staying on the line until its end
    permits exactly one extra Black move in the budget. -/
inductive Schedule : Nat → Position → List (Nat × Nat) → Prop where
  | last {k s} (finish : Position.Win s (k + 1)) : Schedule k s []
  | move {k s x y tail} (step : Step s x (bit y) k)
      (line : Schedule k (s.next x y) tail) :
      Schedule (k + 1) s ((x, y) :: tail)

theorem Schedule.win {k s path} (h : Schedule k s path) : s.Win (k + 1) := by
  induction h with
  | last finish => exact finish
  | move step _ ih => exact step.join ih (Nat.le_succ _)

end Gomoku.Slant
