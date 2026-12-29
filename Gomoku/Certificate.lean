import Gomoku.Finish
import Gomoku.Spread
import Gomoku.Tracker

/-!
A strategy fragment begins just after a Black move. It covers a set of
White replies. Sets may overlap. Coverage of every legal reply is required
at each Black move, including moves in a continuation used for many replies.
-/

namespace Gomoku

/-- On every represented board, after any legal White move in the mask,
    Black can win in at most k more black stones. Safety of the current
    White turn is checked separately, at the preceding Black move. -/
def Answers (k b r p t mask : Nat) : Prop :=
  ∀ w, Represents b r p t w → ∀ y, Free b w y → mask.testBit y = true →
    Wins k b (put w y)

/-- The last constructor splices in a separately proved fragment. -/
inductive Plan where
  | threat (q line : Nat)
  | single (y x : Nat) (next : Plan)
  | group (s x : Nat) (next : Plan)
  | join (left right : Plan)
  | proved (k b r p t mask : Nat) (h : Answers k b r p t mask)

abbrev Coverage := Nat → Nat → Nat → Nat → Nat → Nat

def Correct (f : Coverage) : Prop := ∀ k b r p t, Answers k b r p t (f k b r p t)

/-- All cells are accounted for by the reply mask or a known stone. -/
def full (b r m : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.lor (Nat.lor b r) m) board) board

/-- The possible stones do not fill the board. -/
def room (b p : Nat) : Bool :=
  !(Nat.beq (Nat.land (Nat.lor b p) board) board)

def play (f : Coverage) (x k b r p t : Nat) : Bool :=
  let b' := put b x
  let t' := block t x
  Nat.ble 1 k && ready b p x && safe t' && room b' p &&
    full b' r (f (Nat.sub k 1) b' r p t')

/-- Return zero on a failed branch. A valid sibling may still cover its cells. -/
def run : Plan → Coverage
  | .threat q i => fun k b _ p _ =>
      if Nat.ble 1 k && ready b p q && completes b q i then Nat.xor board (bit q) else 0
  | .single y x a => fun k b r p t =>
      if play (run a) x k b (put r y) (put p y) (raiseRisk t (through y)) then bit y else 0
  | .group s x a => fun k b r p t =>
      if play (run a) x k b r (Nat.lor p s) (raiseRisk t (spread s)) then s else 0
  | .join a c => fun k b r p t => Nat.lor (run a k b r p t) (run c k b r p t)
  | .proved j a l u v m _ => fun k b r p t =>
      if Nat.beq k j && Nat.beq b a && Nat.beq r l && Nat.beq p u && Nat.beq t v
      then m else 0

variable {k b r p t w m x y : Nat}

theorem full_sound (ok : full b r m = true) (h : Represents b r p t w)
    (hy : Free b w y) : m.testBit y = true := by
  have eq : ((b ||| r ||| m) &&& board) = board := Nat.beq_eq.mp ok
  have hr : r.testBit y = false := by
    rw [← Bool.not_eq_true]
    exact fun e => Bool.false_ne_true (hy.2.2.symm.trans (h.certain y e))
  have hit := congrArg (fun n : Nat => n.testBit y) eq
  simpa only [Nat.testBit_and, Nat.testBit_or, (board_spec _).mpr hy.1,
    hy.2.1, hr, Bool.false_or, Bool.and_true] using hit

theorem room_sound (ok : room b p = true) (h : Represents b r p t w) :
    ∃ y, Free b w y := by
  have ne : (b ||| p) &&& board ≠ board := by
    simp only [room, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at ok
    exact ok
  apply Classical.byContradiction
  intro none
  apply ne
  apply Nat.eq_of_testBit_eq
  intro y
  rw [Nat.testBit_and, Nat.testBit_or]
  cases e : board.testBit y with
  | false => exact Bool.and_false _
  | true =>
    have h1 := (board_spec y).mp e
    cases hb : b.testBit y
    · cases hw : w.testBit y
      · exact False.elim (none ⟨y, h1, hb, hw⟩)
      · rw [h.possible y hw]; rfl
    · rfl

theorem play_sound {f : Coverage} (hf : Correct f) (ok : play f x k b r p t = true)
    (h : Represents b r p t w) : Wins k b w := by
  simp only [play, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨pos, free⟩, quiet⟩, vac⟩, all⟩ := ok
  have hx := ready_sound free h.possible
  have hb := h.black hx
  cases k with
  | zero => omega
  | succ k =>
    refine advance hx (room_sound vac hb) (fun _ => hb.no_five quiet) ?_
    intro y hy
    exact hf _ _ _ _ _ w hb y hy (full_sound all hb hy)

theorem run_sound (a : Plan) : Correct (run a) := by
  induction a with
  | threat q i =>
    intro n b r p t w h y hy hit
    simp only [run] at hit
    split at hit
    · rename_i ok
      simp only [Bool.and_eq_true, Nat.ble_eq] at ok
      have free := ready_sound ok.1.2 h.possible
      have ne : y ≠ q := by
        rintro rfl
        change (board ^^^ bit y).testBit y = true at hit
        rw [Nat.testBit_xor, (board_spec y).mpr hy.1, (bit_spec y y).mpr rfl] at hit
        contradiction
      have fw : (put w y).testBit q = false := by
        rw [← Bool.not_eq_true, put_spec]
        simp [ne, free.2.2]
      cases n with
      | zero => have := ok.1.1; omega
      | succ n => exact .finish q ⟨free.1, free.2.1, fw⟩ (completes_sound ok.2)
    · simp at hit
  | single z x a ih =>
    intro k b r p t w h y hy hit
    simp only [run] at hit
    split at hit
    · rename_i ok
      obtain rfl := (bit_spec z y).mp hit
      exact play_sound ih ok (h.white hy)
    · simp at hit
  | group s x a ih =>
    intro k b r p t w h y hy hit
    simp only [run] at hit
    split at hit
    · rename_i ok
      exact play_sound ih ok (h.group hy hit (fun _ hi hx => spread_spec hi hx hit))
    · simp at hit
  | join a c ia ic =>
    intro k b r p t w h y hy hit
    change (run a k b r p t ||| run c k b r p t).testBit y = true at hit
    rw [Nat.testBit_or, Bool.or_eq_true] at hit
    exact hit.elim (ia k b r p t w h y hy) (ic k b r p t w h y hy)
  | proved j a l u v mask h =>
    intro k b r p t w rep y hy hit
    simp only [run] at hit
    split at hit
    · rename_i ok
      simp only [Bool.and_eq_true, Nat.beq_eq] at ok
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ok
      exact h w rep y hy hit
    · simp at hit

theorem certify (a : Plan) (k b r p t m : Nat)
    (ok : Nat.beq (run a k b r p t) m = true) : Answers k b r p t m := by
  rw [← Nat.beq_eq.mp ok]
  exact run_sound a k b r p t

/-- White has just answered the centre opening at y. -/
def openingRisk (y : Nat) : Nat :=
  raiseRisk (block initialLines 112) (through y)

theorem opening (a : Plan) (y k x : Nat) (hy : y < 225) (ne : y ≠ 112)
    (ok : play (run a) x k (bit 112) (bit y) (bit y) (openingRisk y) = true) :
    Wins k (bit 112) (bit y) := by
  have center : Free 0 0 112 := by simp [Free]
  have e (z : Nat) : put 0 z = bit z := by
    change 0 ||| bit z = bit z
    simp
  have reply : Free (put 0 112) 0 y := by
    rw [e]
    refine ⟨hy, ?_, by simp⟩
    rw [← Bool.not_eq_true, bit_spec]
    exact Ne.symm ne
  have h := (Represents.empty.black center).white reply
  rw [e, e] at h
  exact play_sound (run_sound a) ok h

theorem checkOpening (a : Plan) (y k x : Nat)
    (ok : (Nat.ble y 224 && !Nat.beq y 112 &&
      play (run a) x k (bit 112) (bit y) (bit y) (openingRisk y)) = true) :
    Wins k (bit 112) (bit y) := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at ok
  exact opening a y k x (by omega) ok.1.2 ok.2

end Gomoku
