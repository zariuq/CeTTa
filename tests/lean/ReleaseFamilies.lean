import Init

namespace Edition

universe u v

inductive Chain (α : Type u) : Type u where
  | stop
  | more (item : α) (rest : Chain α)

inductive Tree (α : Type u) : Type u where
  | branch (item : α) (children : Chain (Tree α))

structure Pair (α : Type u) (β : Type v) where
  left : α
  right : β

inductive At {α : Sort u} (a : α) : α → Prop where
  | here : At a a

def first {α : Type u} {β : Type v} (p : Pair α β) := p.left

theorem project {α : Type u} {β : Type v} (a : α) (b : β) :
    At (first (Pair.mk a b)) a := At.here

noncomputable def root {α : Type u} : Tree α → α :=
  fun t => Tree.rec (motive_1 := fun _ => α) (motive_2 := fun _ => α → α)
    (fun a _ _ => a) (fun a => a) (fun _ _ _ a => a) t

-- Keep i as an index, even in versions that can promote it to a parameter.
set_option inductive.autoPromoteIndices false in
inductive PointAt : Nat → Prop where
  | place (i : Nat) : PointAt i

theorem canEliminate {i : Nat} (h : PointAt i) : i = i :=
  @PointAt.rec (fun j _ => j = j) (fun n => Eq.refl n) i h

end Edition

-- Reduction of a quotient lift through a lambda and under application.
namespace ReadQuot

universe u

def get {α : Sort u} (q : Quot (@Eq α)) : α :=
  Quot.lift (fun x : α => x) (fun _ _ h => h) q

theorem roundTrip {α : Sort u} (x : α) : get (Quot.mk (@Eq α) x) = x := rfl

theorem underLambda {α : Sort u} (x : α) :
    (fun q => get (α := α) q) (Quot.mk (@Eq α) x) = x := rfl

def apply {α : Sort u} {β : Sort u} (f : α → β) (q : Quot (@Eq α)) : β := f (get q)

theorem underApplication {α : Sort u} {β : Sort u} (f : α → β) (x : α) :
    apply f (Quot.mk (@Eq α) x) = f x := rfl

end ReadQuot
