import Gomoku

/-! Check every theorem in the project, including every strategy fragment. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut thms : Nat := 0
  let mut roots : Nat := 0
  let mut tables : Nat := 0
  let mut fragments : Nat := 0
  for mod in env.header.moduleNames, part in env.header.moduleData do
    if !(`Gomoku).isPrefixOf mod then continue
    modules := modules + 1
    for info in part.constants do
      if let .axiomInfo _ := info then
        throwError "axiom declared by the project: {info.name}"
      if let .thmInfo t := info then
        thms := thms + 1
        if t.value.getAppFn.isConstOf ``Gomoku.checkOpening then roots := roots + 1
        if t.value.getAppFn.isConstOf ``Gomoku.certify then
          if (`Gomoku.Slant).isPrefixOf t.name && t.name.getPrefix == `Gomoku.Slant then
            tables := tables + 1
          else
            fragments := fragments + 1
        for dep in ← collectAxioms t.name do
          unless allowed.contains dep do
            throwError "unexpected axiom {dep} in {t.name}"
  unless roots == 34 && tables == 9 do throwError "incomplete opening coverage ({roots} direct, {tables} response tables)"
  logInfo m!"{modules} project modules, {thms} theorems, {roots} direct openings, {tables} response tables, {fragments} subproofs"
  logInfo "No project axioms. All theorem dependencies passed."

open Gomoku Gomoku.Rules

example : Force 33 .black empty empty := first_player_wins
example : Force 32 .white (place empty (7, 7)) empty := center_wins
example : ∃ f : Strategy, f empty empty = (7, 7) ∧ WinsWith f 17 empty empty := winning_strategy

#check Gomoku.first_player_wins
#check Gomoku.winning_strategy
#print axioms Gomoku.run_sound
#print axioms Gomoku.certify
#print axioms Gomoku.checkOpening
#print axioms Gomoku.win127
#print axioms Gomoku.win128
#print axioms Gomoku.every_reply
#print axioms Gomoku.empty_win
#print axioms Gomoku.center_wins
#print axioms Gomoku.other_replies
#print axioms Gomoku.first_player_wins
#print axioms Gomoku.winning_strategy
#print axioms Gomoku.Slant.schedule
#print axioms Gomoku.Slant.via_alternative
#print axioms Gomoku.center31_of_diagonal
#print axioms Gomoku.within31_if
#print axioms Gomoku.strategy31_if
#print axioms Gomoku.Slant.Ending.sound
#print axioms Gomoku.Slant.final_quota
#print axioms Gomoku.Slant.diagonal_quota
#print axioms Gomoku.opening_quota
#print axioms Gomoku.at_most_120_exceptions
#check Gomoku.at_most_120_exceptions
#check Gomoku.within31_if
#print axioms Gomoku.Rules.no_exceptions_iff
#print axioms Gomoku.Rules.FewLate.bound
#check Gomoku.at_most_96_exceptions_ply35
#print axioms Gomoku.opening_quota_ply35
#print axioms Gomoku.at_most_96_exceptions_ply35
#print axioms Gomoku.at_most_96_exceptions_ply35_bound
