/-! The product of two matrices of digits 0 and 1, where 1 + 1 = 0. A matrix with n rows of n digits is one number with n * n binary
digits, row after row. The theorem says what is left of a product when it is divided by a prime number. `check_number_growth.py` puts
other numbers in the place of `side` and of the remainder, and compares what the files cost. -/
namespace Matrix

def side : Nat := 24
/- The first digit of each row. -/
def firsts : Nat := Nat.div (2 ^ (side * side) - 1) (2 ^ side - 1)
/- Digits that follow no simple rule. -/
def digits (base : Nat) : Nat := Nat.mod (Nat.shiftRight (base ^ (side * side)) 7) (2 ^ (side * side))
/- Column k of A, times row k of B. -/
def part (A B k : Nat) : Nat :=
  Nat.mul (Nat.land (Nat.shiftRight A k) firsts) (Nat.mod (Nat.shiftRight B (side * k)) (2 ^ side))
def product (A B : Nat) : Nat → Nat → Nat
  | 0, sum => sum
  | k + 1, sum => product A B k (Nat.xor sum (part A B k))
set_option exponentiation.threshold 1000 in
theorem remainder : Nat.mod (product (digits 5) (digits 7) side 0) 2305843009213693951 = 26952584313743128 := rfl

end Matrix
