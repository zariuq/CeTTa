prelude
set_option autoImplicit false
universe u v
inductive Two : Type where
  | a : Two
  | b : Two
noncomputable def flip (x : Two) : Two := Two.rec (motive := fun _ => Two) Two.b Two.a x
inductive Eq' {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq' a a
theorem flip_flip (x : Two) : Eq' (flip (flip x)) x :=
  Two.rec (motive := fun x => Eq' (flip (flip x)) x) (Eq'.refl Two.a) (Eq'.refl Two.b) x
inductive N : Type where
  | zero : N
  | succ : N → N
noncomputable def N.add (m n : N) : N := N.rec (motive := fun _ => N) m (fun _ ih => N.succ ih) n
theorem N.congr_succ (m n : N) (h : Eq' m n) : Eq' (N.succ m) (N.succ n) :=
  Eq'.rec (motive := fun b _ => Eq' (N.succ m) (N.succ b)) (Eq'.refl (N.succ m)) h
theorem N.zero_add (n : N) : Eq' (N.add N.zero n) n :=
  N.rec (motive := fun n => Eq' (N.add N.zero n) n) (Eq'.refl N.zero) (fun n ih => N.congr_succ (N.add N.zero n) n ih) n
