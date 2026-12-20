import Lean
open Lean Elab Command

/-! Recursions that a theorem holds up, for `lean_search_data.metta`. A theorem has no equation.
Lean's kernel unfolds it here all the same, and the elaborator does not, so the last two
theorems are given to the kernel as they are. -/

namespace Held
inductive Num | zero | succ (n : Num)
structure Both (a b : Num) : Prop where
  left : a = a
  right : b = b
theorem both (a b : Num) : Both a b := ⟨rfl, rfl⟩
noncomputable def first {a b : Num} (h : Both a b) : Num :=
  Both.rec (motive := fun _ => Num) (fun _ _ => a) h

run_elab do
  let num := mkConst ``Num
  let same (a b : Expr) := mkApp3 (mkConst ``Eq [.one]) num a b
  let refl (a : Expr) := mkApp2 (mkConst ``Eq.refl [.one]) num a
  let at_ (a b : Expr) := mkApp3 (mkConst ``first) a b (mkApp2 (mkConst ``both) a b)
  let zero := mkConst ``Num.zero
  -- for two numbers that are given, and for any two
  addDecl (.thmDecl { name := `Held.closed, levelParams := [], type := same (at_ zero zero) zero, value := refl zero })
  let (a, b) := (mkBVar 1, mkBVar 0)
  let over (k : Expr → Expr) (e : Expr) := k (k e)
  addDecl (.thmDecl { name := `Held.opened, levelParams := []
                      type := over (mkForall `a .default num) (same (at_ a b) a)
                      value := over (mkLambda `a .default num) (refl a) })
end Held
