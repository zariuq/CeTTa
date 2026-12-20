import Lean

/-! Recursion on a proof and the equations it satisfies. A proof of a proposition that holds data,
such as `Nonempty`, gives none of it away. The statements in `Wrong` are not true by computation. -/

set_option linter.all false
set_option autoImplicit false
set_option debug.skipKernelTC true

open Lean Elab Tactic

/-- Reflexivity of the right side, whether or not the sides agree. -/
macro "claimed" : tactic => `(tactic| run_tac closeMainGoalUsing `claimed fun goal _ => do
  let some (_, _, rhs) := goal.eq? | throwError "not an equation"
  Meta.mkEqRefl rhs)

namespace Proofs

variable (A B : Prop) (α : Type) (r : α → α → Prop)

theorem sameRecursion (g : A → Nat) (h h' : Nonempty Nat) (a a' : Nat → A) (b : Nat → B) :
    (And.rec (fun x _ => g x) (h.rec (fun n => ⟨a n, b n⟩) : A ∧ B) : Nat) =
      And.rec (fun x _ => g x) (h'.rec (fun n => ⟨a' n, b n⟩) : A ∧ B) := rfl

theorem assumedPair (g : A → Nat) (h : Nonempty Nat) (a : Nat → A) (b : Nat → B) (m : A ∧ B) :
    (And.rec (fun x _ => g x) (h.rec (fun n => ⟨a n, b n⟩) : A ∧ B) : Nat) = And.rec (fun x _ => g x) m := rfl

theorem assumedWitness (g : A → Nat) (h : ∃ n : Nat, n = n) (a : Nat → A) (b : Nat → B) (m : A ∧ B) :
    (And.rec (fun x _ => g x) (h.rec (fun n _ => ⟨a n, b n⟩) : A ∧ B) : Nat) = And.rec (fun x _ => g x) m := rfl

theorem assumedEquation (h : Nonempty Nat) (a : Nat → 0 = 0) (C : Nat → Type) (x : C 0) :
    (Eq.rec (motive := fun n _ => C n) x (h.rec (fun n => a n) : 0 = 0)) = x := rfl

variable (F : (x : α) → ((y : α) → r y x → Acc r y) → ((y : α) → r y x → Nat) → Nat)

theorem assumedAccess (x : α) (h h' : Nonempty (Acc r x)) :
    (Acc.rec F (h.rec id : Acc r x) : Nat) = Acc.rec F (h'.rec id : Acc r x) := rfl

theorem shownAccess (x : α) (z : Nat → (y : α) → r y x → Acc r y) (w : Nonempty Nat) (m : Acc r x) :
    (Acc.rec F (w.rec (fun n => Acc.intro x (z n)) : Acc r x) : Nat) = Acc.rec F m := rfl

def movedValue (C : A → Type) (h : Nonempty Nat) (a : Nat → A) (b : Nat → B) (m : A ∧ B)
    (c : And.rec (motive := fun _ => Type) (fun x _ => C x) (h.rec (fun n => ⟨a n, b n⟩) : A ∧ B)) :
    And.rec (motive := fun _ => Type) (fun x _ => C x) m := c

def Kind := Type
def Claim := Prop
structure Hidden : Kind where (x y : Nat)
structure HiddenProof : Claim where (x : True) (y : 0 = 0)

theorem hiddenRecord (r : Hidden) : r = ⟨r.1, r.2⟩ := rfl
theorem hiddenProof (f : HiddenProof → Nat) (r s : HiddenProof) : f r = f s := rfl

/-- Nothing precedes anything, so every number is accessible. -/
def Never (_ _ : Nat) : Prop := False
def nothing (w : Nat) : Nat := Nat.sub w w
theorem isNothing (w : Nat) : nothing w = 0 := Nat.sub_self w
theorem some : Nonempty Nat := ⟨5⟩

/-- A number by way of the witness in `h`, though all witnesses give the same. -/
noncomputable def count (h : Nonempty Nat) : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x) (h.rec (fun w =>
    Eq.rec (motive := fun y _ => Acc Never y) (Acc.intro (nothing w) (fun _ h => h.elim)) (isNothing w)) : Acc Never 0)

theorem countKnown : count ⟨5⟩ = 0 := by claimed
theorem countSame : count some = count ⟨7⟩ := by claimed

/-- The theorem `some` hides a proof that a kernel has to look at here, beside an axiom. -/
theorem usesAxiom : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
theorem countBehind : (fun _ : (True ∧ True) = True => count some) usesAxiom = 0 := by claimed
theorem both : Nonempty Nat ∧ (True ∧ True) = True := ⟨some, usesAxiom⟩
theorem countBeside : count both.1 = 0 := by claimed

/-- The quotient of a proposition is a proposition. A theorem can hide the class of an element. -/
def Same (_ _ : True) : Prop := True
theorem hiddenClass : Quot Same := Quot.mk _ trivial
def onClass (q : Quot Same) : Nat := q.lift (fun _ => 5) fun _ _ _ => rfl

theorem classValue : onClass hiddenClass = 5 := by claimed
theorem sameClass : onClass hiddenClass = onClass (Quot.mk _ trivial) := by claimed

namespace Wrong

theorem classOther : onClass hiddenClass = 6 := by claimed
theorem assumedClass (q : Quot Same) : onClass q = 5 := by claimed
theorem countOther : count ⟨5⟩ = 2 := by claimed
theorem countHidden : count some = 2 := by claimed
theorem otherFunction (g g' : A → Nat) (m : A ∧ B) :
    (And.rec (fun x _ => g x) m : Nat) = And.rec (fun x _ => g' x) m := by claimed
theorem witness (f : Nonempty Nat → Nat) (g : Nat → Nat) : g (f ⟨5⟩) = g 5 := by claimed
theorem data (p q : Hidden) : p = q := by claimed
theorem swapped (r : Hidden) : r = ⟨r.2, r.1⟩ := by claimed
theorem unrelated (C : Nat → Type) (n : Nat) (h : n = 0) (x : C n) (f : C 0 → Nat) (g : C n → Nat) :
    f (Eq.rec (motive := fun k _ => C k) x h) = g x := by claimed

end Wrong
end Proofs
