import Gomoku.Endgame
import Gomoku.Openings.SideReplies

/-!
White chooses a diagonal neighbour of the centre. The coordinates in
the line comments are rotated by 180 degrees, so the first two stones
are called H8 and G7. The bit indices refer to the canonical orientation.
Only the named reply continues the line. Every other legal White move
has a certified win by ply 31. The final subtree counts the remaining exceptions.
-/

namespace Gomoku.Slant

def after02 := Position.start.next 112 128

theorem valid02 : after02.Valid :=
  Position.extend Position.start_valid (by unfold Free; decide +kernel)
    (by unfold Free; decide +kernel)

-- 3. I7 G9
theorem step03 : Step after02 126 (bit 98) 14 :=
  Step.check valid02 answers03 (by decide +kernel)

def after04 := after02.next 126 98

-- 5. I6 G6
theorem step05 : Step after04 141 (bit 143) 13 :=
  Step.check (step03.next (by decide +kernel)) answers05 (by decide +kernel)

def after06 := after04.next 141 143

-- 7. G5 H9
theorem step07 : Step after06 158 (bit 97) 12 :=
  Step.check (step05.next (by decide +kernel)) answers07 (by decide +kernel)

def after08 := after06.next 158 97

-- 9. G8 J9
theorem step09 : Step after08 113 (bit 95) 11 :=
  Step.check (step07.next (by decide +kernel)) answers09 (by decide +kernel)

def after10 := after08.next 113 95

-- 11. F9 H7
theorem step11 : Step after10 99 (bit 127) 10 :=
  Step.check (step09.next (by decide +kernel)) answers11 (by decide +kernel)

def after12 := after10.next 99 127

-- 13. I8 I9
theorem step13 : Step after12 111 (bit 96) 9 :=
  Step.check (step11.next (by decide +kernel)) answers13 (by decide +kernel)

def after14 := after12.next 111 96

-- 15. K9 J8
theorem step15 : Step after14 94 (bit 110) 8 :=
  Step.check (step13.next (by decide +kernel)) answers15 (by decide +kernel)

def after16 := after14.next 94 110

-- 17. I5 I4
theorem step17 : Step after16 156 (bit 171) 7 :=
  Step.check (step15.next (by decide +kernel)) answers17 (by decide +kernel)

def after18 := after16.next 156 171

/-- At most 30 sequences of the next six White replies require Black
    to keep the extra move in reserve. -/
theorem final_quota : Quota 7 after18.black after18.white 30 := by
  rw [← ending_count]
  exact Ending.sound (step17.next (by decide +kernel)) (by decide +kernel)

theorem diagonal_quota : Quota 15 (bit 112) (bit 128) 30 :=
  step03.keep <| step05.keep <| step07.keep <| step09.keep <|
  step11.keep <| step13.keep <| step15.keep <| step17.keep final_quota

/-- A second choice on ply 7. White has to answer G8 with I8 to
    avoid an already certified 31-ply line. -/
theorem alternative : Step after06 113 (bit 111) 12 :=
  Step.check (step05.next (by decide +kernel)) answers07b (by decide +kernel)

def alternative08 := after06.next 113 111

theorem via_alternative (h : alternative08.Win 12) : after02.Win 15 := by
  have six : after06.Win 13 := alternative.join h (by decide)
  have four : after04.Win 14 := step05.join six (by decide)
  exact step03.join four (by decide)

/-- In the canonical diagonal opening it takes eight specified
    Black/White pairs to reach the only extension of the 31-ply budget.
    The last pair ends at ply 18, so seven more Black moves fit in 31. -/
theorem schedule : Schedule 15 after02
    [(126, 98), (141, 143), (158, 97), (113, 95),
     (99, 127), (111, 96), (94, 110), (156, 171)] :=
  .move step03 <| .move step05 <| .move step07 <| .move step09 <|
  .move step11 <| .move step13 <| .move step15 <| .move step17 <|
  .last final_quota.win

theorem via_main : after02.Win 16 := schedule.win


/-- Under a relaxed 35-ply deadline for exception lines (2 extra Black moves),
    at most 24 sequences of White's next six replies require extra moves. -/
theorem final_quota_ply35 : QuotaWith 2 7 after18.black after18.white 24 := by
  rw [← ending35_count]
  exact Ending.soundWith (step17.next (by decide +kernel)) (by decide +kernel)

theorem diagonal_quota_ply35 : QuotaWith 2 15 (bit 112) (bit 128) 24 :=
  step03.keepWith <| step05.keepWith <| step07.keepWith <| step09.keepWith <|
  step11.keepWith <| step13.keepWith <| step15.keepWith <| step17.keepWith final_quota_ply35

end Gomoku.Slant

namespace Gomoku

theorem win128 : Wins 16 (bit 112) (bit 128) := Slant.via_main

end Gomoku
