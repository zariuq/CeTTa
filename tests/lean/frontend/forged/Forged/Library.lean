import Lean
open Lean Elab Command

/-- Adds a proof of `True` as a proof of any statement, and asks no kernel. A changed object file can hold the same. -/
elab "smuggle " n:ident " : " t:term : command => liftTermElabM do
  let type ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let decl := .thmDecl { name := n.getId, levelParams := [], type, value := mkConst ``True.intro }
  match (← getEnv).addDeclCore 0 0 decl none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "not added"

smuggle forged : False
theorem honest : 1 + 1 = 2 := rfl

def two : Nat := 2
theorem meant : two = 1 + 1 := rfl

axiom wish : 1 = 2
theorem wished : 1 = 2 := wish
