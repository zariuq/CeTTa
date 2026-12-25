/-! Programs that take a function as an argument and carry it from step to step. Each theorem says what one
of them computes, and the proposition before it has another value. `lean_computed_kernel.metta` checks this
file; the file with one of these propositions in the place of the theorem's; and that a loop with sixteen
times as many rounds costs no more than thirty-two times as much. -/
namespace Functions

/- Every step makes another function from the one that it has, and asks for its value at one number and at
a proof about it. -/
def every : (n : Nat) → ((k : Nat) → k < n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n (Nat.lt_succ_self n) && every n (fun k h => f k (Nat.lt_succ_of_lt h))
def not_by_every : Prop := every 5 (fun k _ => Nat.blt k 4) = true
theorem by_every : every 5 (fun k _ => Nat.blt k 5) = true := rfl

/- The type of the function is hidden behind a definition. -/
def Test (n : Nat) : Type := (k : Nat) → k < n → Bool
def hidden : (n : Nat) → Test n → Bool
  | 0, _ => true
  | n + 1, f => f n (Nat.lt_succ_self n) && hidden n (fun k h => f k (Nat.lt_succ_of_lt h))
def not_by_hidden : Prop := hidden 5 (fun k _ => Nat.blt k 4) = true
theorem by_hidden : hidden 5 (fun k _ => Nat.blt k 5) = true := rfl

/- A step uses the function twice, at different arguments. -/
def doubled : Nat → (Nat → Nat) → Nat
  | 0, f => f 0 + f 1
  | n + 1, f => doubled n (fun x => f (x + n) + f (2 * x))
def not_by_doubled : Prop := doubled 5 (fun x => x * x + 1) = 11126
theorem by_doubled : doubled 5 (fun x => x * x + 1) = 11125 := rfl

/- The function is a constant with one of its two arguments, and works on a type that is an argument too. -/
def often {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => often n f (f x)
def not_by_often : Prop := often 5 (Nat.add 7) Nat.zero = 36
theorem by_often : often 5 (Nat.add 7) Nat.zero = 35 := rfl

/- The function stands in the field of a structure. -/
structure Walk where
  go : Nat → Nat
  start : Nat
def walked : Nat → Walk → Nat
  | 0, w => w.start
  | n + 1, w => walked n { go := w.go, start := w.go w.start }
def not_by_walked : Prop := walked 5 ⟨fun x => 2 * x, 3⟩ = 48
theorem by_walked : walked 5 ⟨fun x => 2 * x, 3⟩ = 96 := rfl

/- The function takes a function. -/
def higher : Nat → ((Nat → Nat) → Nat) → Nat
  | 0, F => F (fun x => x + 1)
  | n + 1, F => higher n (fun g => F (fun x => g (x + n)))
def not_by_higher : Prop := higher 5 (fun g => g 3 + g 4) = 28
theorem by_higher : higher 5 (fun g => g 3 + g 4) = 29 := rfl

/- A decision over all numbers below 3, which carries the proposition and its decision. -/
def small (n : Nat) : Bool := decide (∀ x : Fin 3, x.val < n)
def not_by_small : Prop := small 2 = true
theorem by_small : small 3 = true := rfl

/- An operation that is read from a table, and a law for all pairs. -/
def read : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, k + 1 => read l k
def symmetric (l : List Nat) : Bool :=
  decide (∀ x y : Fin 3, read l (3 * x.val + y.val) = read l (3 * y.val + x.val))
def not_by_symmetric : Prop := symmetric [0, 1, 2, 1, 2, 0, 2, 1, 1] = true
theorem by_symmetric : symmetric [0, 1, 2, 1, 2, 0, 2, 0, 1] = true := rfl

/- A value whose type has the argument of the recursion in it. -/
def last : (n : Nat) → Option (Fin n)
  | 0 => none
  | n + 1 => match last n with
    | none => some ⟨n, Nat.lt_succ_self n⟩
    | some x => some ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩
def found {n : Nat} : Option (Fin n) → Nat
  | none => 0
  | some x => x.val
def not_by_last : Prop := found (last 4) = 4
theorem by_last : found (last 4) = 3 := rfl

/- A value that is carried along an equation. -/
def moved (n : Nat) (h : n = 3) (x : Fin n) : Nat := (h ▸ x : Fin 3).val
def not_by_moved : Prop := moved 3 rfl ⟨2, Nat.le_refl 3⟩ = 1
theorem by_moved : moved 3 rfl ⟨2, Nat.le_refl 3⟩ = 2 := rfl

/- The number of rounds of this loop is another one in some of the tests. -/
theorem rounds : often 25 (fun x => x + 1) 0 = 25 := rfl
end Functions
