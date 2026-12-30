import Lean
open Lean Elab Command

/-- Two declarations that Lean's own kernel refuses because of the environment, and not because of their terms: a name
that is there already, and a constant that is only on a branch that was given up. -/
elab "again" : command => liftTermElabM do
  let nat := mkConst ``Nat
  let define (name : Name) (value : Expr) : Declaration :=
    .defnDecl { name, levelParams := [], type := nat, value, hints := .abbrev, safety := .safe }
  let add (decl : Declaration) : TermElabM Unit := do
    match (← getEnv).addDeclCore 0 0 decl none with
    | .ok env => setEnv env
    | .error _ => throwError "refused"
  let start ← getEnv
  add (define `twice (mkNatLit 1))
  try add (define `twice (mkNatLit 2)); logError "a name got a second value" catch _ => pure ()
  add (define `gone (mkNatLit 1))
  setEnv start
  try add (define `lost (mkConst `gone)); logError "a constant that is not there was used" catch _ => pure ()
  add (define `twice (mkNatLit 2))

set_option Elab.async false
again
example : twice = 2 := rfl
