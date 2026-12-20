import Lean
/-!
Random terms with what Lean's own functions make of them, written for
`lean_kernel_terms.metta`: `lean --run RandomTerms.lean SEED COUNT`.
-/
open Lean

abbrev Gen := StateM Nat

/-- A number below `n`. -/
def below (n : Nat) : Gen Nat := modifyGet fun s =>
  let t := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  (t / 4294967296 % n, t)

def pick {α : Type} [Inhabited α] (xs : Array α) : Gen α := return xs[(← below xs.size)]!

partial def randomLevel (depth : Nat) : Gen Level := do
  match ← below (if depth = 0 then 4 else 8) with
  | 0 => return .zero
  | 1 | 2 => return .param `u
  | 3 => return .param `v
  | 4 | 5 => return .succ (← randomLevel (depth - 1))
  | 6 => return .max (← randomLevel (depth - 1)) (← randomLevel (depth - 1))
  | _ => return .imax (← randomLevel (depth - 1)) (← randomLevel (depth - 1))

/-- A term with loose variables below `loose` and free variables from `free`. -/
partial def randomTerm (free : Array Expr) (loose depth : Nat) : Gen Expr := do
  if depth = 0 || (← below 8) = 0 then
    match ← below 9 with
    | 0 => return .sort (← randomLevel 2)
    | 1 => return .const `c [← randomLevel 1, ← randomLevel 1]
    | 2 => return .const `d []
    | 3 => return .lit (.natVal (← below 5))
    | 4 => return .lit (.strVal (← pick #["", "a", "ab"]))
    | 5 | 6 => if free.isEmpty then return .const `d [] else pick free
    | _ => if loose = 0 then return .const `e [] else return .bvar (← below loose)
  else
    let sub := randomTerm free loose (depth - 1)
    let under := randomTerm free (loose + 1) (depth - 1)
    match ← below 9 with
    | 0 | 1 => return .lam `x (← sub) (← under) .default
    | 2 | 3 => return .forallE `x (← sub) (← under) .default
    | 4 => return .letE `x (← sub) (← sub) (← under) false
    | 5 => return .proj `S (← below 3) (← sub)
    | _ => return .app (← sub) (← sub)

/-- Levels put in for `u` and `v`, without any simplification. -/
def putLevels (a b : Level) : Level → Level
  | .param n => if n = `u then a else if n = `v then b else .param n
  | .succ l => .succ (putLevels a b l)
  | .max l m => .max (putLevels a b l) (putLevels a b m)
  | .imax l m => .imax (putLevels a b l) (putLevels a b m)
  | l => l

partial def writeLevel : Level → String
  | .zero => "Zero"
  | .succ l => s!"(Succ {writeLevel l})"
  | .max l m => s!"(Max {writeLevel l} {writeLevel m})"
  | .imax l m => s!"(IMax {writeLevel l} {writeLevel m})"
  | .param n => if n = `u then "(Param 0)" else "(Param 1)"
  | .mvar _ => "?"

def listed (xs : List String) : String := "(" ++ " ".intercalate xs ++ ")"

partial def write : Expr → String
  | .bvar i => toString i
  | .fvar x => s!"(Var {x.name.getString!})"
  | .sort l => s!"(Sort {writeLevel l})"
  | .const c ls => s!"(Const (\"{c}\") {listed (ls.map writeLevel)})"
  | .app f a => s!"(App {write f} {write a})"
  | .lam _ a b _ => s!"(Lam {write a} {write b})"
  | .forallE _ a b _ => s!"(Pi {write a} {write b})"
  | .letE _ a v b _ => s!"(Let {write a} {write v} {write b})"
  | .proj s i a => s!"(Proj (\"{s}\") {i} {write a})"
  | .lit (.natVal n) => s!"(Nat {n})"
  | .lit (.strVal s) => s!"(Str {listed (s.toList.map fun c => toString c.toNat)})"
  | _ => "?"

def freeVariable (k : Nat) : Expr := .fvar ⟨.str .anonymous (toString k)⟩

def variables : Array Expr := #[freeVariable 0, freeVariable 1, freeVariable 2, freeVariable 3]

def truth (b : Bool) : String := if b then "true" else "false"

/-- The first level above the free variables of a term. -/
def above (e : Expr) : Nat :=
  (List.range 4).foldl (fun n k => if e.hasAnyFVar (· == ⟨.str .anonymous (toString k)⟩) then k + 1 else n) 0

def cases : Gen (List String) := do
  let depth := 1 + (← below 5)
  let values := #[← randomTerm variables 0 2, ← randomTerm variables 0 1]
  let opened ← randomTerm variables 2 depth
  let closed ← randomTerm variables 0 depth
  let k ← below 4
  let a ← randomLevel 2
  let b ← randomLevel 1
  let levelled := closed.replaceLevel fun l => some (putLevels a b l)
  let pair := listed (values.toList.map write)
  return [
    s!"(Open {write opened} {pair} {write (opened.instantiate values)})",
    s!"(Close {k} {write closed} {write (closed.abstract #[freeVariable k])})",
    s!"(Put (1 3) {write closed} {pair} {write (closed.replaceFVars #[freeVariable 1, freeVariable 3] values)})",
    s!"(Levels {write closed} ({writeLevel a} {writeLevel b}) {write levelled})",
    s!"(Marks {write opened} {opened.looseBVarRange} {above opened} {truth opened.hasLevelParam} {truth (opened.find? (·.isLet)).isSome})"]

def main (args : List String) : IO Unit := do
  let seed := (args.head?.bind String.toNat?).getD 1
  let count := (args[1]?.bind String.toNat?).getD 100
  let mut state := seed
  IO.println s!"; What Lean makes of random terms (RandomTerms.lean, seed {seed}, {count} rounds)."
  for _ in List.range count do
    let (lines, next) := cases.run state
    state := next
    for l in lines do IO.println s!"!(case-from-lean {l})"
