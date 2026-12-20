Parameter In : set -> set -> prop.
Parameter Empty : set.
Parameter UnivOf : set -> set.
Definition Subq : set -> set -> prop := fun X Y:set => forall x:set, x :e X -> x :e Y.
Theorem Subq_refl : forall X:set, Subq X X.
let X.
let x.
assume H : x :e X.
exact H.
Qed.
