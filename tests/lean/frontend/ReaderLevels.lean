import Lean

open Lean
set_option Elab.async false

run_cmd Elab.Command.liftTermElabM do
  let declare (key : Name) (params : List Name) (ty value : Expr) : Elab.Term.TermElabM Unit :=
    addDecl <| .defnDecl {
      name := key, levelParams := params, type := ty, value
      hints := .abbrev, safety := .safe }
  let u := Level.param `u
  let v := Level.param `v
  let two := [`u, `v]
  declare `agree two (mkSort (.succ (.max u v))) (mkSort (.max v u))
  declare `keepIMax two (mkSort (.succ (.imax u v))) (mkSort (.imax u v))
  let refused ← try
    declare `zeroMatters two (mkSort (.succ (.max u v))) (mkSort (.imax u v))
    pure false
  catch _ => pure true
  unless refused do throwError "imax was read as max at a possibly zero level"
  let names := (List.range 33).map fun i => Name.num `parameter i
  let last := Level.param (Name.num `parameter 32)
  declare `lastLevel names (mkSort (.succ last)) (mkSort last)
  let levels : List Level := (List.replicate 32 Level.zero) ++ [Level.succ Level.zero]
  let term := mkConst `lastLevel levels
  declare `high [] (mkSort (.succ (.succ .zero))) term
  let wrong ← try
    declare `low [] (mkSort (.succ .zero)) term
    pure false
  catch _ => pure true
  unless wrong do throwError "the last universe argument was lost"
  let mut tower := Level.param `v
  for _ in [0:768] do
    tower := .succ tower
  declare `many [`v] (mkSort (.succ tower)) (mkSort tower)
  let short ← try
    declare `offByOne [`v] (mkSort tower) (mkSort tower)
    pure false
  catch _ => pure true
  unless short do throwError "one successor disappeared from a large level"
