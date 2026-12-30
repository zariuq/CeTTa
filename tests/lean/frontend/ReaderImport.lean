module
prelude
public import Init.WF
import Init.Data.Nat.Basic

-- Nat.fix uses a theorem of a module that this file does not re-export.
@[expose] public def useImportedRecursion := @WellFounded.Nat.fix
