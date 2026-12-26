/-! Each declaration mentions a constant at a place at which nothing would need it to see what the
declaration says: a file in which this constant is not declared, or only later, or only as an unsafe one, is
wrong all the same. Everything here is accepted. -/
namespace Places

/-- An argument that a function throws away. -/
def inArgument : Nat := Nat.zero
def argument : Nat := (fun _ : Nat => Nat.zero) inArgument

/-- The type and the value of a variable that is not used. -/
def inTypeOfLet : Type := Nat
def typeOfLet : Nat := let _x : inTypeOfLet := Nat.zero; Nat.zero
def inValueOfLet : Nat := Nat.zero
def valueOfLet : Nat := let _x : Nat := inValueOfLet; Nat.zero

/-- A branch that does not run, and the type that all branches have. -/
def inBranch : Nat := Nat.zero
noncomputable def branch : Nat := Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ _ => inBranch) Nat.zero
def inMotive : Type := Nat
noncomputable def motive : Nat := Nat.rec (motive := fun _ => inMotive) Nat.zero (fun _ n => n) Nat.zero

/-- The type of a variable of a function that is thrown away, and of one that is given nothing. -/
def inDomain : Type := Nat
def domain : Nat := (fun _ : Nat → Nat => Nat.zero) (fun _ : inDomain => Nat.zero)
def inBody : Nat := Nat.zero
def body : Nat := (fun _ : Nat → Nat => Nat.zero) (fun _ => inBody)

/-- A proof that is thrown away, and one that stands in a statement: all proofs are equal. -/
theorem inProof : True := True.intro
theorem proof : True := (fun _ : True => True.intro) inProof
theorem inProofs : True := True.intro
theorem proofs : @Eq True True.intro inProofs := rfl

/-- What a computation passes by. -/
def second (_ n : Nat) : Nat := n
def inRun : Nat := Nat.zero
theorem run : second inRun Nat.zero = Nat.zero := rfl
def inSame : Nat := Nat.zero
theorem same : Nat.succ inSame = Nat.succ inSame := rfl

/-- What is not computed at all: a statement, the value of what is opaque, a type that is an axiom's. -/
def inAxiom : Nat := Nat.zero
axiom assumed : inAxiom = Nat.zero
def inOpaque : Nat := Nat.zero
opaque hidden : Nat := inOpaque
def inType : Type := Nat
def type : inType := Nat.zero

/-- The types of a declaration of types: of a parameter, of an index, of a field, an index of the result, and a
parameter of a type in which the new one is nested. -/
def inParameter : Type := Nat
inductive Parameter (_n : inParameter) : Type
  | mk : Parameter _n
def inIndex : Type := Nat
inductive Index : inIndex → Type
  | mk (n : inIndex) : Index n
def inField : Type := Nat
inductive Field : Type
  | mk : inField → Field
def inResult : Nat := Nat.zero
inductive Result : Nat → Type
  | mk : Result inResult
inductive Box (_n : Nat) (A : Type) : Type
  | mk : A → Box _n A
def inNested : Nat := Nat.zero
inductive Nested : Type
  | mk : Box inNested Nested → Nested

/-- A type, a constructor, a recursor, an axiom and an opaque constant in an argument that is thrown away. -/
inductive Kind : Type
  | mk : Kind
def kind : Nat := (fun _ : Type => Nat.zero) Kind
noncomputable def recursor : Nat := (fun _ => Nat.zero) @Kind.rec.{1}
axiom anyone : Nat
noncomputable def ofAxiom : Nat := (fun _ : Nat => Nat.zero) anyone
opaque someone : Nat
def ofOpaque : Nat := (fun _ : Nat => Nat.zero) someone

/-- A structure and its field. -/
structure Point where
  x : Nat
def field : Nat := (fun _ : Nat => Nat.zero) (Point.mk Nat.zero).1

/-- The quotient, and what it needs of the equality. -/
def classes : Nat := (fun _ : Type => Nat.zero) (Quot (@Eq Nat))
theorem classesOf : Quot.lift (fun _ : Nat => Nat.zero) (fun _ _ _ => rfl) (Quot.mk (@Eq Nat) Nat.zero) = Nat.zero := rfl
end Places
