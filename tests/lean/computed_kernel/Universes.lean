/-! Programs to which a universe or a statement is handed, as the parameter of a type, by a variable, or
inside the type of a function. Each theorem says what a program computes at some arguments, and holds
because both sides are the same by computing. The proposition before it has another value.
`lean_computed_kernel.metta` checks this file; the file with one of these propositions in the place of the
theorem's; the file with another universe at one place; and that a loop with sixteen times as many rounds
costs no more than thirty-two times as much. -/
namespace Universes
universe u v

structure Held (A : Sort u) where
  number : Nat
  thing : A

def Held.next {A : Sort u} (x : Held A) : Held A := ⟨x.number + 1, x.thing⟩

def Held.after {A : Sort u} (x : Held A) : Nat → Held A
  | 0 => x
  | n + 1 => (x.after n).next

def rounds {A : Sort u} (a : A) (n : Nat) : Nat := (Held.after ⟨1, a⟩ n).number

/- The thing is a type, and so its type is a universe. -/
def not_by_type : Prop := rounds Nat 3 = 5
theorem by_type : rounds Nat 3 = 4 := rfl

/- The thing is a statement. -/
def not_by_statement : Prop := rounds True 3 = 5
theorem by_statement : rounds True 3 = 4 := rfl

/- The thing is a proof of a statement that begins with a quantifier. -/
def not_by_proof : Prop := rounds (fun n : Nat => Eq.refl n) 3 = 5
theorem by_proof : rounds (fun n : Nat => Eq.refl n) 3 = 4 := rfl

/- The same with a structure for proofs, and with a function that is applied to the proof in each round. -/
structure With (P : Prop) where
  number : Nat
  proof : P

def With.next {P : Prop} (h : P → P) (w : With P) : With P := ⟨w.number + 1, h w.proof⟩

def With.after {P : Prop} (h : P → P) (w : With P) : Nat → With P
  | 0 => w
  | n + 1 => (w.after h n).next h

def proved (n : Nat) : Nat :=
  (With.after (P := ∀ n : Nat, n = n) (fun h n => h n) ⟨1, fun _ => rfl⟩ n).number
def not_by_with_proof : Prop := proved 3 = 1
theorem by_with_proof : proved 3 = 4 := rfl

/- A function from a universe to the same one, whose level is written in another way. -/
def widened : Nat := rounds (A := Sort (max u v) → Sort (max v u)) (fun A => A) 3
def not_by_two_ways : Prop := widened.{u, v} = 5
theorem by_two_ways : widened.{u, v} = 4 := rfl

/- A universe goes from call to call, and the last one hands it to a type. -/
def handed (A : Sort u) (a : A) : Nat → Nat
  | 0 => rounds a 2
  | n + 1 => handed A a n + 1
def not_by_calls : Prop := handed Type Nat 4 = 8
theorem by_calls : handed Type Nat 4 = 7 := rfl

/- Which type it is depends on a number, and at this one it is a universe. -/
def choice (n : Nat) : Type 1 :=
  match n with
  | 0 => Type
  | _ + 1 => ULift.{1} Nat
def not_by_choice : Prop := rounds (A := choice 0) Nat 3 = 5
theorem by_choice : rounds (A := choice 0) Nat 3 = 4 := rfl

/- A loop that takes the structure apart and puts it together again in each round. -/
def Held.again {A : Sort u} (x : Held A) (n : Nat) : Nat :=
  match n with
  | 0 => x.number
  | k + 1 => match x with
    | ⟨m, a⟩ => Held.again ⟨m, a⟩ k
def not_by_loop : Prop := Held.again ⟨1, Nat⟩ 25 = 2
theorem by_loop : Held.again ⟨1, Nat⟩ 25 = 1 := rfl
end Universes
