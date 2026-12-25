/-! Types with the recursors that Lean makes for them. The definitions called `small` are the types
that the recursors of four of them would have if they went only into Prop. -/
namespace Recursors

/- Into every universe go the recursors of a type that is never a proposition, and of a proposition
with no constructor, with one that has only a proof, or with one that has no field. The last two
propositions compute with K. -/
inductive Bit : Type
  | off
  | on
inductive Never : Prop
inductive Proved (p : Prop) : Prop
  | intro (h : p) : Proved p
inductive Same {α : Type} (a : α) : α → Prop
  | refl : Same a a
inductive Always : Prop
  | intro : Always

/- Only into Prop go those of a proposition with a field that is data, with two constructors, or
together with another one. -/
inductive Inhabited (α : Type) : Prop
  | intro (a : α) : Inhabited α
inductive Either (p q : Prop) : Prop
  | left (h : p) : Either p q
  | right (h : q) : Either p q
mutual
inductive Here (p : Prop) : Prop
  | intro (h : p) : Here p
  | back (h : There p) : Here p
inductive There (p : Prop) : Prop
  | intro (h : Here p) : There p
end

def Bit.small : Prop :=
  ∀ {motive : Bit → Prop} (_ : motive Bit.off) (_ : motive Bit.on) (t : Bit), motive t
def Never.small : Prop := ∀ (motive : Never → Prop) (t : Never), motive t
def Proved.small : Prop :=
  ∀ {p : Prop} {motive : Proved p → Prop} (_ : ∀ h : p, motive (Proved.intro h)) (t : Proved p),
    motive t
def Same.small : Prop :=
  ∀ {α : Type} {a : α} {motive : (b : α) → Same a b → Prop} (_ : motive a Same.refl) {b : α}
    (t : Same a b), motive b t
end Recursors
