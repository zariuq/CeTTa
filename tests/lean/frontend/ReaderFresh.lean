import Lean
open Lean
set_option Elab.async false

run_cmd Elab.Command.liftTermElabM do
  let nat := mkConst ``Nat
  let give (name : Name) (n : Nat) := addDecl (.defnDecl {
    name, levelParams := [], type := nat, value := mkRawNatLit n
    hints := .abbrev, safety := .safe })
  let other := Name.str (.num `_branch 0) "item"
  give other 0
  let here ← getEnv
  give `item 1
  setEnv here
  give `item 2
  addDecl <| .thmDecl {
    name := `kept, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat (mkConst other) (mkRawNatLit 0)
    value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 0) }
  addDecl <| .thmDecl {
    name := `later, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat (mkConst `item) (mkRawNatLit 2)
    value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 2) }
