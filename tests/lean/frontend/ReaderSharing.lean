import Lean

open Lean
set_option Elab.async false

-- Reuse the same term objects in distinct declarations, including after
-- a refusal. Both table growth and clearing have to preserve the value.
run_cmd Elab.Command.liftTermElabM do
  let nat := mkConst ``Nat
  let succ := mkConst ``Nat.succ
  let zero := mkRawNatLit 0
  let mut spine := zero
  for _ in [0:2304] do
    spine := mkApp succ spine
  let shared := mkLet `x nat (mkAnnotation `saved spine)
    (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 0))
  let claim (name : Name) (e : Expr) (n : Nat) : Elab.Term.TermElabM Unit :=
    addDecl <| .thmDecl {
      name, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) nat e (mkRawNatLit n)
      value := mkApp2 (mkConst ``Eq.refl [1]) nat e }
  claim `deep spine 2304
  let refused ← try
    claim `changed shared 4607
    pure false
  catch _ => pure true
  unless refused do throwError "a changed result was accepted"
  claim `sharedValue shared 4608
  let apply := mkApp (mkLambda `x .default nat (mkApp succ (mkBVar 0))) shared
  claim `underBinder apply 4609
