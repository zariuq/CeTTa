import Lean.Elab.BuiltinEvalCommand

/- A checked theorem of accessibility supplies the major premise of a
recursive elimination. In a release that inspects proofs, count how many
integer divisions by two it takes to reach zero. -/
namespace Indexed

noncomputable def divisions (n : Nat) (a : Acc (fun i j : Nat => i < j) n) : Nat :=
  @Acc.rec Nat (fun i j : Nat => i < j) (fun _ _ => Nat)
    (fun x _ ih => if h : 0 < x then ih (x / 2) (Nat.div_lt_self h (by decide)) + 1 else 0)
    n a

theorem access (n : Nat) : Acc (fun i j : Nat => i < j) n :=
  Nat.lt_wfRel.wf.apply n

-- Ask the kernel directly. The elaborator can leave the proof opaque
-- even in an edition whose kernel looks through it.
open Lean in
run_meta do
  let x := mkNatLit 80
  let y := mkNatLit 7
  let lhs := mkApp2 (mkConst ``divisions) x (mkApp (mkConst ``access) x)
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) lhs y
  let witness := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) y
  addDecl (.thmDecl { name := `Indexed.result, type := ty, value := witness, levelParams := [] })

end Indexed
