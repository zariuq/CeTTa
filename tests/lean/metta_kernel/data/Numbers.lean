/-! Operations on literals that only the laws of the operation make cheap, for
`lean_kernel_literals.metta`. -/

theorem add_large : Nat.add 100000 200000 = 300000 := rfl
theorem sub_large : Nat.sub 300000 100000 = 200000 := rfl
theorem mul_large : Nat.mul 300000 100000 = 30000000000 := rfl
theorem pow_large : Nat.pow 10 30 = 1000000000000000000000000000000 := rfl
theorem shift_large : Nat.shiftLeft 5 40 = 5497558138880 := rfl
theorem beq_large : Nat.beq 300000 300000 = true := rfl
theorem ble_large : Nat.ble 300000 200000 = false := rfl
