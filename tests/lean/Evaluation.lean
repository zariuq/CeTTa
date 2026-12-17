import Init

namespace Evaluation

def forward (f : Nat → Nat → Nat) := f

theorem returnsFunction (a b : Nat) :
    forward (fun x _ => x) a b = a := rfl

def ops : (Nat → Nat → Nat) × Unit := (Nat.sub, ())

theorem storedOperation : Nat.beq (ops.1 65543 65536) 7 = true := rfl

theorem emptyBytes : String.toByteArray "" = ByteArray.empty := rfl

def keep (n : Nat) := n

theorem commonOffset (n _m : Nat) :
    Nat.add (keep n) 1000000000 = Nat.add n 1000000000 := rfl

noncomputable def isSuccessor (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) n

theorem headOnly (a : Nat) : isSuccessor (a + 17) = true := rfl

theorem headStep (a : Nat) : Nat.pred (a + 17) = a + 16 := rfl

def suspendedSuccessor := Nat.succ (Nat.pow 2 127)

theorem outerConstructor : isSuccessor suspendedSuccessor = true := rfl

theorem signedMinimum : Int64.minValue.toInt = -(2 ^ 63 : Int) := rfl

-- Witnesses for both signs of Bezout's identity, both endpoints and
-- a logarithm with an input larger than a machine word.
theorem gcdLeft : Nat.gcd 462 1071 = 21 := rfl
theorem gcdRight : Nat.gcd 1071 462 = 21 := rfl
theorem gcdZero : Nat.gcd 0 42 = 42 := rfl
theorem gcdOtherZero : Nat.gcd 42 0 = 42 := rfl
theorem gcdLarge : Nat.gcd 123456789 987654321 = 9 := rfl
theorem logarithm : Nat.log2 1267650600228229401496703205376 = 100 := rfl
unseal Nat.modCore in
theorem remainder : Nat.modCore 100 37 = 26 := rfl
unseal Nat.modCore in
theorem remainderZero : Nat.modCore 42 0 = 42 := rfl

theorem powerZero : Nat.beq (Nat.pow (Nat.pow 2 127) 0) 1 = true := rfl
theorem productZero : Nat.beq (Nat.mul (Nat.pow 2 127) 0) 0 = true := rfl
theorem divisionZero : Nat.beq (Nat.div (Nat.pow 2 127) 0) 0 = true := rfl

inductive Side where
  | left
  | right

noncomputable def choose (s : Side) (a b : Nat) : Nat :=
  Side.rec (motive := fun _ => Nat) a b s

def costly : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n.succ) 128

theorem skip : choose .left 1 costly = choose .left 1 2 := rfl

def useWhen (take : Bool) (later : Unit → Nat) : Nat :=
  if take then later () else 1

theorem unusedFunction :
    useWhen (Nat.beq 113 114) (fun _ => Nat.pow 2 127) =
    useWhen (Nat.beq 113 114) (fun _ => 19) := rfl

def diagonal {α : Sort u} (x y : α) (h : x = y) : Bool :=
  @Eq.rec α x (fun _ _ => Bool) true y h

def firstList : List Nat := [33, 65539]
def nextList : List Nat := [33, Nat.add 65536 3]

theorem listDiagonal (h : firstList = nextList) :
    diagonal firstList nextList h = true := rfl

def chooseLeft (x _y : Nat) : Nat := x

theorem openDiagonal (x y : Nat) (h : [x] = [chooseLeft x y]) :
    diagonal [x] [chooseLeft x y] h = true := rfl

theorem proofDiagonal {n : Nat} (p q : n = n) (h : p = q) :
    diagonal p q h = true := rfl

theorem scalarLists :
    decide (["é", "😀"] = ["é", String.ofList ['😀']]) = true := rfl

noncomputable def selector (n : Nat) : Side :=
  Nat.rec (motive := fun _ => Side) .left (fun _ s => s) n

theorem computed :
    choose (selector (keep 127)) (keep 1) 2 = choose (selector 127) 1 2 := rfl

opaque hidden (x : Nat) : Nat := x

def countFrom (start : Nat) :=
  Nat.rec (motive := fun _ => Nat) start (fun _ n => n.succ) 96

theorem skipOpaque : Nat.beq (choose .left 113 (hidden 113)) (countFrom 17) = true := rfl

theorem separateScopes : Nat.beq (countFrom 11) (countFrom 43) = false := rfl

def seed : Nat := 11

theorem readSeed : Nat.beq (countFrom seed) 107 = true := rfl

theorem twoLocalSeeds :
    (let x := 11; Nat.beq (countFrom x) 107) = true ∧
    (let x := 12; Nat.beq (countFrom x) 108) = true :=
  ⟨rfl, rfl⟩

-- The family parameter is a lambda. The same parameter occurs in the
-- constructor, the type of the receiver and its eta expansion.
theorem dependentPair (t : PSigma (fun _ : Unit => Unit)) :
    t = ⟨t.1, t.2⟩ := rfl

end Evaluation
