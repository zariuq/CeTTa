import Lean
open Lean Elab Command

/-- The same names on four branches of the elaboration, with other meanings. Only the last branch stays. -/
elab "branches" : command => liftTermElabM do
  let nat := mkConst ``Nat
  let equal (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
  let add (value claimed : Nat) : TermElabM Unit := do
    addDecl <| .defnDecl { name := `value, levelParams := [], type := nat, value := mkNatLit value
                           hints := .abbrev, safety := .safe }
    addDecl <| .thmDecl { name := `value_is, levelParams := [], type := equal (mkConst `value) (mkNatLit claimed)
                          value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit claimed) }
  let start ← getEnv
  add 1 1
  setEnv start
  add 2 2
  setEnv start
  try
    add 3 2
    logError "3 = 2 was accepted"
  catch _ => pure ()
  setEnv start
  add 4 4

-- An error of the kernel is to come while the command runs, not later.
set_option Elab.async false
branches
example : value = 4 := value_is
