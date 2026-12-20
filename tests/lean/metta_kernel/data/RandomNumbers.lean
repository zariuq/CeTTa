/-!
The operations on random numbers as Lean computes them, written for
`lean_kernel_numbers.metta`: `lean --run RandomNumbers.lean SEED COUNT`.
-/

abbrev Gen := StateM Nat

def word : Gen Nat := modifyGet fun s =>
  let t := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  (t / 4294967296, t)

def below (n : Nat) : Gen Nat := return (← word) % n

/-- Small, middle and large numbers, and often the same number or a neighbour. -/
def number (other : Nat) : Gen Nat := do
  match ← below 8 with
  | 0 => below 3
  | 1 | 2 => below 20
  | 3 => below 1000
  | 4 => return other
  | 5 => return other + 1
  | 6 => word
  | _ => return ((← word) * 4294967296 + (← word)) * 4294967296 + (← word)

def cases : Gen (List String) := do
  let m ← number 7
  let n ← number m
  let k ← below 40
  let binary (name : String) (f : Nat → Nat → Nat) := s!"!(value-from-lean {name} ({n} {m}) (lit {f m n}))"
  let small (name : String) (f : Nat → Nat → Nat) := s!"!(value-from-lean {name} ({k} {m}) (lit {f m k}))"
  let truth (name : String) (f : Nat → Nat → Bool) :=
    s!"!(value-from-lean {name} ({n} {m}) {if f m n then "Bool.true" else "Bool.false"})"
  return [binary "add" Nat.add, binary "sub" Nat.sub, binary "mul" Nat.mul, small "pow" Nat.pow,
    small "shiftLeft" Nat.shiftLeft, small "shiftRight" Nat.shiftRight, binary "div" Nat.div,
    binary "modWrap" Nat.mod, binary "modCore" Nat.mod, binary "gcd" Nat.gcd, binary "land" Nat.land,
    binary "lor" Nat.lor, binary "xor" Nat.xor, truth "beq" Nat.beq, truth "ble" Nat.ble,
    s!"!(value-from-lean log2 ({m}) (lit {Nat.log2 m}))"]

def main (args : List String) : IO Unit := do
  let seed := (args.head?.bind String.toNat?).getD 1
  let count := (args[1]?.bind String.toNat?).getD 100
  let mut state := seed
  IO.println s!"; What Lean computes for random numbers (RandomNumbers.lean, seed {seed}, {count} rounds)."
  for _ in List.range count do
    let (lines, next) := cases.run state
    state := next
    for l in lines do IO.println l
