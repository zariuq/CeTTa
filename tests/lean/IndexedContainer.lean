namespace IndexedContainer

-- A relation nested through a container with two indices. Only the
-- parameter p may be captured by the relation passed to Related.
inductive Related (R : Nat → Nat → Prop) : Nat → Nat → Prop where
  | both {a b} (h : R a b) : Related R a b
  | later {a b} (h : Related R a b) : Related R a.succ b.succ

inductive Reach (p : Nat) : Nat → Nat → Prop where
  | start : Reach p p p
  | more {a b} (items : Related (Reach p) a b) : Reach p a b.succ

theorem step (p : Nat) : Reach p p.succ p.succ.succ :=
  .more (.later (.both .start))

inductive At (A : Nat → Type) : Nat → Type where
  | get {n} (x : A n) : At A n
  | up {n} (x : At A n) : At A n.succ

inductive Layers (α : Type) : Nat → Type where
  | base (x : α) : Layers α 0
  | more {n} (x : At (Layers α) n) : Layers α n.succ

noncomputable def contents {α : Type} {n} (t : Layers α n) : α :=
  Layers.rec (motive_1 := fun _ _ => α) (motive_2 := fun _ _ => α)
    (fun x => x) (fun _ x => x) (fun _ x => x) (fun _ x => x) t

theorem peel (a _b : Nat) :
    contents (.more (.up (.get (.base a)))) = a := rfl

-- Specializing a polymorphic pair in a list recomputes max u v.
-- The two list motives below both live at level zero.
inductive Entries (Key : Type u) (Value : Type v) where
  | mk : List (Key × Value) → Entries Key Value

inductive Table where
  | batch : List Table → Table
  | fields : Entries Bool Table → Table

theorem populated : Nonempty Table := ⟨.fields (.mk [(true, .batch [])])⟩

end IndexedContainer
