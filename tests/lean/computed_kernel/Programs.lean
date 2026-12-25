/-! Each theorem says what a program computes at some arguments, and holds because both sides are the
same by computing. The proposition before it has another value. `lean_computed_kernel.metta` checks this
file; the file with one of these propositions in the place of the theorem's; that two sides with the same
long part are not computed; that a loop with sixteen times as many rounds costs no more than thirty-two
times as much; and that a loop whose rounds go back two steps costs no more than eight times as much as
one whose rounds go back one step. -/
namespace Programs

/- A choice that waits for a call. -/
def less (a b : Nat) : Nat :=
  match Nat.blt a b with
  | true => b
  | false => a
def not_by_less : Prop := less 3 5 = 3
theorem by_less : less 3 5 = 5 := rfl

/- Choices inside a choice. -/
def middle (a b c : Nat) : Nat :=
  match Nat.blt a b with
  | true => match Nat.blt b c with
    | true => c
    | false => b
  | false => a
def not_by_middle : Prop := middle 3 5 4 = 4
theorem by_middle : middle 3 5 4 = 5 := rfl

/- A loop with an argument that changes. -/
def sum (n accumulator : Nat) : Nat :=
  match n with
  | 0 => accumulator
  | k + 1 => sum k (accumulator + 1)
def not_by_sum : Prop := sum 5 2 = 8
theorem by_sum : sum 5 2 = 7 := rfl

/- A loop that ends early. -/
def find (n k : Nat) : Bool :=
  match n with
  | 0 => false
  | m + 1 => match Nat.beq k m with
    | true => true
    | false => find m k
def not_by_find : Prop := find 9 3 = false
theorem by_find : find 9 3 = true := rfl

/- A recursion whose calls stay below a constructor. -/
def twice (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => Nat.succ (Nat.succ (twice k))
def not_by_twice : Prop := twice 5 = 11
theorem by_twice : twice 5 = 10 := rfl

/- A recursion that goes back two steps. -/
def fibonacci (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | k + 2 => fibonacci (k + 1) + fibonacci k
def not_by_fibonacci : Prop := fibonacci 9 = 33
theorem by_fibonacci : fibonacci 9 = 34 := rfl

/- A decision, which is a value beside a proof. -/
def most (n m : Nat) : Bool := decide (n ≤ m)
def not_by_most : Prop := most 3 5 = false
theorem by_most : most 3 5 = true := rfl
def larger (a b : Nat) : Nat := if a < b then b else a
def not_by_larger : Prop := larger 3 5 = 3
theorem by_larger : larger 3 5 = 5 := rfl

/- A definition with levels, at a type and an instance. -/
def order (x y : Nat) : Ordering := @Ord.compare.{0} Nat instOrdNat x y
def not_by_order : Prop := order 3 5 = Ordering.eq
theorem by_order : order 3 5 = Ordering.lt := rfl

/- The same value by two programs that have no part in common. -/
def total (l : List Nat) : Nat :=
  match l with
  | [] => 0
  | x :: l => x + total l
def up (n : Nat) : List Nat :=
  match n with
  | 0 => []
  | k + 1 => up k ++ [k]
def down (n : Nat) : List Nat :=
  match n with
  | 0 => []
  | k + 1 => k :: down k
def not_by_both : Prop := total (up 9) = total (down 10)
theorem by_both : total (up 9) = total (down 9) := rfl

/- A part that takes 2 ^ 40 steps and is on both sides. The proposition is put in the place of the
theorem's, which has the proof of both. -/
def long (n x : Nat) : Nat :=
  match n with
  | 0 => x + 1
  | k + 1 => long k (long k x)
def by_long : Prop := long 40 0 + (1 + 0) = long 40 0 + 1
theorem long_itself : long 40 0 + 1 = long 40 0 + 1 := rfl

/- The number of rounds of this loop is another one in some of the tests. The proposition is put in the
place of the theorem's. -/
def by_two (n accumulator : Nat) : Nat :=
  match n with
  | 0 => accumulator
  | 1 => accumulator + 1
  | k + 2 => by_two k (accumulator + 2)
def rounds_by_two : Prop := by_two 25 0 = 25
theorem rounds : sum 25 0 = 25 := rfl
end Programs
