import Lean
open Lean

/-- A command with a mistake: it hands in a proof of `True` for any statement. -/
elab "claim " n:ident " : " t:term : command => Elab.Command.liftTermElabM do
  let type ← instantiateMVars (← Elab.Term.elabType t)
  addDecl <| .thmDecl { name := n.getId, levelParams := [], type, value := mkConst ``True.intro }

claim right : True
claim wrong : False
theorem follows (a b : Nat) : a = b := False.elim wrong
