/-! Types that are nested in types at other levels, for `lean_statements.metta`. Where levels stand in the
place of the level parameters of an earlier declaration, Lean's kernel simplifies them, and two nested types
are the same only if their levels are written in the same way. Each type here is nested in `Wrap` in both
fields of its constructor: in the first one below another type, at a level that is simplified, and in the
second one as it stands here. Everything here is accepted. -/
namespace Levels
universe u v w

inductive Wrap (α : Sort u) : Sort (max 1 u)
  | mk : α → Wrap α
inductive Two (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v)
  | mk : α → β → Two α β
inductive Function (α : Sort u) (β : Sort v) : Sort (max 1 (imax u v))
  | mk : Wrap.{imax u v} (α → β) → Function α β
inductive Pair (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v)
  | mk : Wrap.{max (max 1 u) v} (Two α β) → Pair α β

/-- `imax 2 3` becomes `3`: the two are the same. -/
inductive Above : Type 2
  | node : Function.{2, 3} Type Above → Wrap.{3} (Type → Above) → Above
/-- `max (max 1 2) 1` becomes `2`. -/
inductive First : Type 1
  | node : Pair.{2, 1} First Nat → Wrap.{2} (Two First Nat) → First
/-- `imax w (max w 1)` becomes `max w 1`. -/
inductive Open (α : Sort w) : Sort (max w 1)
  | node : Function.{w, max w 1} α (Open α) → Wrap.{max w 1} (α → Open α) → Open α
/-- `max (max 1 1) (w + 1)` becomes `max 1 (w + 1)`. This is `w + 1`, and it is not written so: the two are
different types, and `Second` has a nested type more. -/
inductive Second (α : Type w) : Type w
  | node : Pair.{1, w + 1} Nat (Second α) → Wrap.{w + 1} (Two Nat (Second α)) → Second α

end Levels
