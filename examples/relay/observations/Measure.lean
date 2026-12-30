import Init

/-! A receiving theory for the finite list measurement experiment.
It defines the functions and fixes the propositions, without proofs.
Addition recurses on the first input, as in the MeTTa equations. -/
noncomputable section

namespace Measure

def plus (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun y => y)
    (fun _ ih y => Nat.succ (ih y)) m n

def join (xs ys : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun zs => zs)
    (fun x _ ih zs => List.cons x (ih zs)) xs ys

def len (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) Nat.zero (fun _ _ ih => Nat.succ ih) xs

def rotate (xs ys : List Nat) := join ys xs

def plusZero : Prop := ∀ n : Nat, plus n Nat.zero = n
def plusSucc : Prop := ∀ m n : Nat, plus m (Nat.succ n) = Nat.succ (plus m n)
def comm : Prop := ∀ m n : Nat, plus m n = plus n m
def lengthJoin : Prop := ∀ xs ys : List Nat, len (join xs ys) = plus (len xs) (len ys)
def lengthRotate : Prop := ∀ xs ys : List Nat, len (rotate xs ys) = len (join xs ys)

def times (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.zero)
    (fun _ ih y => plus y (ih y)) m n

def quadratic (l r : Nat) :=
  plus (plus (times l l) (plus (times l r) (times l r))) (times r r)

def assoc : Prop := ∀ k m n : Nat, plus (plus k m) n = plus k (plus m n)
def distribute : Prop :=
  ∀ k m n : Nat, times (plus k m) n = plus (times k n) (times m n)
def swap : Prop := ∀ l m n : Nat, plus l (plus m n) = plus m (plus l n)
def timesZero : Prop := ∀ n : Nat, times n Nat.zero = Nat.zero
def timesSucc : Prop := ∀ m n : Nat, times m (Nat.succ n) = plus m (times m n)
def timesComm : Prop := ∀ m n : Nat, times m n = times n m
def distributeRight : Prop :=
  ∀ l m n : Nat, times l (plus m n) = plus (times l m) (times l n)
def factor : Prop := ∀ l r : Nat, quadratic l r = times (plus l r) (plus l r)

end Measure
