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

-- The parameter order matters. A call in the other order returns
-- a type one universe higher at these two arguments.
-- Both levels occur only in this asymmetric operation on purpose.
set_option linter.checkUnivs false in
def asymmetric.{a,b} : Sort ((imax a b) + 1) := Sort (imax a b)
def smaller : Type := asymmetric.{1,0}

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

namespace LevelOwners

theorem small : ∀ {α : Type} {P : Nonempty α → Prop},
    (∀ a, P (Nonempty.intro a)) → ∀ t, P t :=
  @Nonempty.rec.{1}

theorem large : ∀ {α : Type 1} {P : Option α → Prop},
    P none → (∀ a, P (some a)) → ∀ t, P t :=
  @Option.rec.{0, 1}

theorem classes : ∀ {α : Type} {r : α → α → Prop} {β : Prop} (f : α → β),
    (∀ a b, r a b → f a = f b) → Quot r → β :=
  @Quot.lift.{1, 0}

theorem casesOnClass : ∀ {α : Type} {r : α → α → Prop} {P : Quot r → Prop},
    (∀ a, P (Quot.mk r a)) → ∀ q, P q :=
  @Quot.ind.{1}

end LevelOwners
