/-! Statements that are false because two values differ. Each theorem holds because both sides are the same by
computing, and the proposition before it says that two values are equal that are not. `lean_computed_kernel.metta`
checks this file; and the file with one of these propositions in the place of the theorem's, of which the checker
shows that everything would follow from it. -/
namespace Disproofs
universe u

/- Two numbers: zero and another one, and two that are not zero. -/
def one : Nat := 1
def not_by_zero : Prop := one = 0
theorem by_zero : one = 1 := rfl
def three : Nat := Nat.succ (Nat.succ one)
def not_by_number : Prop := three = 5
theorem by_number : three = 3 := rfl

/- Two constructors without arguments. -/
inductive Side where
  | left
  | middle
  | right
def turned : Side → Side
  | .left => .right
  | .middle => .middle
  | .right => .left
def not_by_constructor : Prop := turned .left = .middle
theorem by_constructor : turned .left = .right := rfl

/- One constructor, whose arguments differ: the first, or the last. -/
structure Place where
  side : Side
  height : Nat
def opposite (p : Place) : Place := ⟨turned p.side, three⟩
def not_by_first : Prop := opposite ⟨.left, 0⟩ = ⟨.middle, 3⟩
theorem by_first : opposite ⟨.left, 0⟩ = ⟨.right, 3⟩ := rfl
def not_by_last : Prop := opposite ⟨.left, 0⟩ = ⟨.right, 2⟩
theorem by_last : opposite ⟨.left, 0⟩ = ⟨.right, 3⟩ := rfl

/- A value with a proof in it. -/
structure Below (n : Nat) where
  value : Nat
  below : Nat.le (Nat.succ value) n
def lowest : Below three := ⟨0, Nat.succ_le_succ (Nat.zero_le _)⟩
def not_by_value : Prop := lowest = ⟨1, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))⟩
theorem by_value : lowest = ⟨0, Nat.succ_le_succ (Nat.zero_le _)⟩ := rfl

/- Lists, of another length or with another member. -/
def reversed (l r : List Side) : List Side :=
  match l with
  | [] => r
  | a :: l => reversed l (a :: r)
def not_by_length : Prop := reversed [.left, .right] [] = [.right]
theorem by_length : reversed [.left, .right] [] = [.right, .left] := rfl
def not_by_member : Prop := reversed [.left, .right] [] = [.right, .middle]
theorem by_member : reversed [.left, .right] [] = [.right, .left] := rfl

/- A type declared through lists of itself, and two types declared together. -/
inductive Tree where
  | node (side : Side) (branches : List Tree)
def grown : Nat → Tree
  | 0 => .node .left []
  | n + 1 => .node .right [grown n]
def not_by_branch : Prop := grown 1 = .node .right [.node .middle []]
theorem by_branch : grown 1 = .node .right [.node .left []] := rfl
mutual
inductive Even where
  | zero
  | next (n : Odd)
inductive Odd where
  | next (n : Even)
end
def two : Even := .next (.next .zero)
def not_by_step : Prop := two = .zero
theorem by_step : two = .next (.next .zero) := rfl

/- A statement at every level. -/
inductive Unity : Type u where
  | unity
def count : List Unity.{u} → Nat
  | [] => 0
  | _ :: l => Nat.succ (count l)
def not_by_level : Prop := count [Unity.unity.{u}] = 0
theorem by_level : count [Unity.unity.{u}] = 1 := rfl

/- A proposition without a constructor. It would follow if one were zero. -/
inductive Never : Prop
theorem from_zero (h : one = 0) : Never :=
  @Eq.rec Nat one (fun n _ => Nat.rec (motive := fun _ => Prop) Never (fun _ _ => True) n) True.intro 0 h
theorem from_one (_ : one = 1) : True := True.intro
def not_by_nothing : Prop := Never
theorem by_nothing : True := from_one rfl

/- Two numbers that are far apart are told from each other by a test, if there is one before them. -/
def tested : Bool := Nat.beq 5 5
def large : Nat := 1000000 * 1000000
def not_by_test : Prop := large = 1000000000001
theorem by_test : large = 1000000000000 := rfl
end Disproofs
