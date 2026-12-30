import Lean

open Lean
set_option Elab.async false

-- Each negative case changes data beyond the part shared with the positive case.
run_cmd Elab.Command.liftTermElabM do
  let check (name : Name) (ty lhs rhs : Expr) (valid : Bool) : Elab.Term.TermElabM Unit := do
    let d := Declaration.thmDecl {
      name, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) ty lhs rhs
      value := mkApp2 (mkConst ``Eq.refl [1]) ty lhs }
    if valid then
      addDecl d
    else
      let rejected ← try
        addDecl d
        pure false
      catch _ => pure true
      unless rejected do throwError "accepted the wrong literal at {name}"
  let nat := mkConst ``Nat
  for i in [0:5] do
    let n := [2^32 - 1, 2^63 - 1, 2^63, 2^64 + 17, 2^512 + 17][i]!
    check (.num `wide i) nat (mkRawNatLit n) (mkNatLit n) true
    check (.num `other i) nat (mkRawNatLit n) (mkRawNatLit (n + 2^64)) false
  let zero := String.singleton (Char.ofNat 0)
  let front := "λ" ++ zero ++ "a" ++ zero
  let text := front ++ "猫"
  let str := mkConst ``String
  check `utf8 str (mkStrLit text) (mkStrLit (front ++ "猫")) true
  check `suffix str (mkStrLit text) (mkStrLit (front ++ "犬")) false
  check `length str (mkStrLit zero) (mkStrLit "") false
  -- A number in a name is a natural, not a machine-sized array index.
  for n in [2^130 + 5, 2^131 + 5] do
    let key := Name.num `largeName n
    addDecl <| .defnDecl {
      name := key, levelParams := [], type := nat, value := mkRawNatLit n
      hints := .abbrev, safety := .safe }
    check (.num `nameValue n) nat (mkConst key) (mkRawNatLit n) true
  for (part, n) in [(front ++ "x", 3), (front ++ "y", 7)] do
    let key := Name.str `withZero part
    addDecl <| .defnDecl {
      name := key, levelParams := [], type := nat, value := mkRawNatLit n
      hints := .abbrev, safety := .safe }
    check (.num `suffixValue n) nat (mkConst key) (mkRawNatLit n) true
  check `mixedNames nat (mkConst (.str `withZero (front ++ "x")))
    (mkConst (.str `withZero (front ++ "y"))) false
