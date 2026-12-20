import Lean

/-! Independent comparison on the simply typed projection fragment. Lean's
    elaborator unifier works on functions over Nat. The native tests use the
    corresponding untyped syntax. Only the resulting projections and conflicts
    are compared. A failure of elaboration is not a proof of unsolvability. -/

open Lean Meta

private def compareOccurrences (n : Nat) (conflict : Bool) : MetaM Bool := do
  let nat := mkConst ``Nat
  let f ← mkFreshExprMVar (← mkArrow nat (← mkArrow nat nat))
  withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
    for i in [:n] do
      let (a,b) := if i % 2 == 0 then (x,y) else (y,x)
      let wanted := if conflict && i + 1 == n then b else a
      unless ← isDefEq (mkApp2 f a b) wanted do return false
    let body ← instantiateMVars f
    let expected ← mkLambdaFVars #[x,y] x
    unless body == expected do
      unless ← isDefEq body expected do throwError "incorrect projection {body}"
    return !body.hasExprMVar

run_meta do
  for n in [1, 2, 4, 8, 16, 32, 64] do
    let saved ← saveState
    unless ← compareOccurrences n false do throwError "missed {n} compatible applications"
    saved.restore
    if n > 1 then
      if ← compareOccurrences n true then throwError "accepted a conflicting last application"
      saved.restore
    let runs := 128
    let start ← IO.monoNanosNow
    for _ in [:runs] do
      unless ← compareOccurrences n false do throwError "lost a projection"
      saved.restore
    let elapsed := (← IO.monoNanosNow) - start
    logInfo m!"{n} applications, {elapsed / runs} ns per elaborator trial"
