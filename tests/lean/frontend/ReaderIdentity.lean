import Lean

open Lean
set_option Elab.async false

-- The two aliases and the final claim are the very same syntax objects
-- in each branch. The constant to which they refer gets a new value.
run_cmd Elab.Command.liftTermElabM do
  let nat := mkConst ``Nat
  let value (n : Name) (x : Expr) := Declaration.defnDecl {
    name := n, type := nat, value := x, levelParams := []
    hints := .abbrev, safety := .safe }
  let via := value `viaReader (mkConst `readerInput)
  let result := value `seenThroughReader (mkConst `viaReader)
  let seven := mkRawNatLit 7
  let claim := Declaration.thmDecl {
    name := `trackBranch, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat (mkConst `seenThroughReader) seven
    value := mkApp2 (mkConst ``Eq.refl [1]) nat seven }
  let start ← getEnv
  for n in [7, 3, 7, 9, 7] do
    setEnv start
    addDecl (value `readerInput (mkRawNatLit n))
    addDecl via
    addDecl result
    let ok ← try
      addDecl claim
      pure true
    catch _ => pure false
    unless ok == (n == 7) do throwError "incorrect branch for {n}"

example : seenThroughReader = 7 := trackBranch
