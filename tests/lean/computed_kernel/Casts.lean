/-! Programs that carry a value along an equation, as an equality test does that Lean derives. Each theorem says
what such a program computes, and holds because both sides are the same by computing. The proposition before it
has another value. `lean_computed_kernel.metta` checks this file; the file with one of these propositions in the
place of the theorem's; and that a loop which asks such a test in every round costs no more than sixteen times as
much as one that compares two numbers. -/
namespace Casts
inductive Step
  | push (n : Nat)
  | add
  deriving DecidableEq
structure Point where
  x : Nat
  y : Nat
  deriving DecidableEq
inductive Tree
  | leaf (n : Nat)
  | node (l r : Tree)
  deriving DecidableEq

/- A test for a constructor with a field. -/
def not_by_step : Prop := decide (Step.push 3 = Step.push 3) = false
theorem by_step : decide (Step.push 3 = Step.push 3) = true := rfl
def not_by_other_step : Prop := decide (Step.push 3 = Step.push 4) = true
theorem by_other_step : decide (Step.push 3 = Step.push 4) = false := rfl

/- For one with two fields. -/
def not_by_point : Prop := decide (Point.mk 3 5 = Point.mk 3 6) = true
theorem by_point : decide (Point.mk 3 5 = Point.mk 3 6) = false := rfl

/- For lists of these. -/
def steps (n : Nat) : List Step :=
  match n with
  | 0 => []
  | k + 1 => Step.push k :: steps k
def not_by_steps : Prop := decide (steps 5 = steps 5) = false
theorem by_steps : decide (steps 5 = steps 5) = true := rfl

/- For a type with two elements of itself in a constructor. -/
def tree (n : Nat) : Tree :=
  match n with
  | 0 => .leaf 0
  | k + 1 => .node (tree k) (.leaf k)
def not_by_trees : Prop := decide (tree 5 = tree 5) = false
theorem by_trees : decide (tree 5 = tree 5) = true := rfl
def not_by_other_trees : Prop := decide (tree 5 = tree 4) = true
theorem by_other_trees : decide (tree 5 = tree 4) = false := rfl

/- A box for the number n is one for 3, if n is 3. -/
structure Box (n : Nat) where
  value : Nat
def moved (n : Nat) (h : n = 3) (x : Box n) : Nat := (h ▸ x : Box 3).value
def not_by_moved : Prop := moved 3 rfl ⟨1⟩ = 2
theorem by_moved : moved 3 rfl ⟨1⟩ = 1 := rfl

/- The equation is assumed. If its sides are the same, the value is computed. If they are not, then nothing is
computed, and the proposition has no such proof. It is put in the place of the theorem's. -/
def carried (n : Nat) (h : n = 3) (x : Nat) : Nat := @Eq.rec Nat n (fun _ _ => Nat) x 3 h
axiom same : 3 = 3
axiom other : 2 = 3
noncomputable def not_by_other : Prop := carried 2 other 5 = 5
theorem by_same : carried 3 same 5 = 5 := rfl

/- The number of rounds of these loops is another one in some of the tests. The proposition is put in the place of
the theorem's. -/
def count (n accumulator : Nat) : Nat :=
  match n with
  | 0 => accumulator
  | k + 1 => if k = k then count k (accumulator + 1) else accumulator
def count_steps (n accumulator : Nat) : Nat :=
  match n with
  | 0 => accumulator
  | k + 1 => if Step.push k = Step.push k then count_steps k (accumulator + 1) else accumulator
def rounds_of_steps : Prop := count_steps 25 0 = 25
theorem rounds : count 25 0 = 25 := rfl
end Casts
