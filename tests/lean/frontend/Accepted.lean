theorem swap (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
theorem add_below (a b c : Nat) (h : a < b) : a + c < b + c := by omega
theorem lengths (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by simp [Nat.add_comm]

inductive Tree (α : Type) | leaf | node (left : Tree α) (value : α) (right : Tree α)
def Tree.size {α : Type} : Tree α → Nat | leaf => 0 | node l _ r => l.size + 1 + r.size
def Tree.mirror {α : Type} : Tree α → Tree α | leaf => leaf | node l x r => node r.mirror x l.mirror
theorem Tree.size_mirror {α : Type} (t : Tree α) : t.mirror.size = t.size := by
  induction t with
  | leaf => rfl
  | node l _ r hl hr => simp only [mirror, size, hl, hr]; omega

/-- The value of a constructor field that nests the type in a list. -/
inductive Rose | node (children : List Rose)
def Rose.leaf : Rose := .node []

/-- Not by structural recursion. -/
def steps (n : Nat) : Nat := if h : n ≤ 1 then 0 else 1 + steps (n / 2)
termination_by n
decreasing_by omega
