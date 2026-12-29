/- The declarations are valid. The reader tests exchange witnesses
   and change arguments inside them, leaving both true claims intact. -/
namespace Witnesses

theorem zero : (0 : Nat) = Nat.zero := rfl
theorem one : (1 : Nat) = 1 := rfl
theorem wrapped : (0 : Nat) = Nat.zero := id zero
theorem again : zero = zero := rfl

def other : Prop := ∀ n : Nat, n * 5 = 0 + n
theorem unit (n : Nat) : n * 1 = 0 + n := by rw [Nat.mul_one, Nat.zero_add]

end Witnesses
