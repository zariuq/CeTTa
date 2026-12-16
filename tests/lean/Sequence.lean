import Init

namespace Sequence

inductive Spine (α : Type u) where
  | endOf
  | next : α → Spine α → Spine α

def fetch (fallback : α) : Spine α → Nat → α
  | .endOf, _ => fallback
  | .next x _, .zero => x
  | .next _ xs, .succ i => fetch fallback xs i

def changed (fallback : α) : Spine α → Nat → α
  | .endOf, _ => fallback
  | .next x _, .zero => x
  | .next _ _, .succ _ => fallback

def shifted (fallback : α) : Spine α → Nat → α
  | .endOf, _ => fallback
  | .next _ _, .zero => fallback
  | .next _ xs, .succ i => shifted fallback xs i

def atOne (x y : Nat) := fetch 13 (.next x (.next y .endOf)) 1

theorem twoEnvironments : Nat.beq (Nat.add (atOne 1 4) (atOne 2 3)) 7 = true := rfl
theorem emptyEnds : Nat.beq (fetch 13 (.next 4 .endOf) 1) 13 = true := rfl
theorem differentTail : Nat.beq (changed 13 (.next 2 (.next 3 .endOf)) 1) 13 = true := rfl
theorem differentHead : Nat.beq (shifted 13 (.next 2 (.next 3 .endOf)) 1) 13 = true := rfl
end Sequence
