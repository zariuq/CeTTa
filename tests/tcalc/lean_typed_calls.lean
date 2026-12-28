/- Source equalities whose conversion needs the enclosing declaration or binder. -/
namespace CallExamples

def applyId.{u} (A : Sort u) (x : A) := x
theorem application (p : Prop) : applyId Prop p = p := rfl
theorem nested (p : Prop) : applyId Prop ((fun x : Prop => x) p) = p := rfl
theorem outer (P : Prop) (h : P) (Q : Prop) : (fun _ : Q => h) = fun _ => h := rfl
theorem inner (P : Prop) (h : P) : (fun q : P => q) h = h := rfl
theorem closed (P : Prop) : (fun _ : P => Prop) = fun _ => Prop := rfl
theorem localValue (A : Type) (x : A) : (let y := x; y) = x := rfl
theorem localRedex (A : Type) (x : A) : (let y := (fun z => z) x; y) = x := rfl
theorem localExtended (A B : Type) (x : A) : (let y := x; fun _ : B => y) = fun _ => x := rfl
theorem dependentLet (P : Prop) :
    (let X := P; fun y : X => y) = (let X := (fun x : Prop => x) P; fun y : X => y) := rfl
theorem zeta (P : Prop) : (let X := P; fun y : X => y) = (fun y : P => y) := rfl
theorem bothSides (f : Prop → Prop → Prop) (P : Prop) :
    f ((fun x => x) P) P = f P ((fun x => x) P) := rfl
theorem atInput (P : Prop) :
    (fun f : Prop → Prop => f P) (fun x => x) = (fun f : Prop → Prop => f P) (fun _ => P) := rfl
theorem moved (A : Type) :
    (fun x : ((fun X : Type => X) A) => x) = (fun x : A => x) := rfl
theorem nestedProduct : ((Prop → Prop) → Type) =
    (fun X => X) ((Prop → Prop) → Type) := rfl
theorem convertedType : ((fun _ : Prop => Type) True) = Type := rfl
theorem convertedSort : ((fun _ : Prop => Type 1) True) = Type 1 := rfl
theorem exposedLambda : (fun p : Prop => p) =
    (fun _ : Prop => fun p : (fun _ : Prop => Prop) True => p) True := rfl
theorem exposedProduct : (Prop → Prop) =
    (fun _ : Prop => ((fun _ : Prop => Prop) True → Prop)) True := rfl
theorem convertedArg (P : Prop) (h : (fun x : Prop => x) P) :
    (fun x : P => x) h = h := rfl
theorem eta (f : Nat → Nat) : (fun x => f x) = f := rfl
theorem irrelevance (P : Prop) (h k : P) : h = k := rfl
theorem projection (a b : Nat) : (a,b).1 = a := rfl
theorem recursion (n : Nat) : Nat.rec 0 (fun _ x => Nat.succ x) (Nat.succ n) =
    Nat.succ (Nat.rec 0 (fun _ x => Nat.succ x) n) := rfl
theorem sameSum : Nat.add 1 1 = Nat.add 2 0 := rfl

end CallExamples
