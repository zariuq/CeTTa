/-! Types that could hide what they are. In the tests the type of `P`, `S` or `Q` is one of the names
`Small` and `Truth`, and the type of `E` or `F` is `Family`, so that a parameter is not seen. -/

inductive N : Type
  | zero
  | succ (n : N)

def Small : Type 1 := Type
def Truth : Type := Prop
def Family : Type 1 := Type → Type
def cited (_ : Small) (_ : Truth) (F : Family) : Family := F

inductive P : Prop
  | mk (n : N) : P

structure S : Type where
  field : N
theorem S.computed (P : N → Prop) (h : P (S.mk (.succ .zero)).field) : P (.succ .zero) := h
theorem S.rebuilt (x : S) (P : S → Prop) (h : P (S.mk x.field)) : P x := h

structure Q : Prop where
  field : ∀ p : Prop, p → p
theorem Q.used (x : Q) (p : Prop) (h : p) : p := x.field p h

mutual
inductive E (A : Type) : Type
  | leaf (a : A)
  | up (f : F A)
inductive F (A : Type) : Type
  | leaf (a : A)
  | down (e : E A)
end
theorem F.computed (P : N → Prop) (h : P (F.rec (motive_1 := fun _ => N) (motive_2 := fun _ => N)
    id (fun _ n => n.succ) id (fun _ n => n.succ) (F.down (E.leaf N.zero)))) : P (.succ .zero) := h

inductive G : Type
  | leaf
  | node (g : F G)
