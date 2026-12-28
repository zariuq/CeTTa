import Init

namespace Guard
universe u

structure Box (α : Sort u) : Sort u where
  item : α

def unbox {α : Sort u} (p : Box α) := p.item

structure Fiber (α : Sort u) (β : α → Sort u) : Sort u where
  base : α
  value : β base

def second {α : Sort u} {β : α → Sort u} (p : Fiber α β) := p.value

theorem take (P : Prop) (h : Box P) : P := unbox h

universe v

structure Pack (α : Sort u) (β : α → Sort v) : Sort (max u v) where
  base : α
  value : β base

def unpack (A : Sort u) (B : A → Sort v) (p : Pack A B) : B p.base :=
  p.value

theorem computePair (A : Sort u) (B : A → Sort v) (x : A) (y : B x) :
    unpack A B ⟨x, y⟩ = y :=
  Eq.refl y

end Guard
