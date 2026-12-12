Definition and : prop -> prop -> prop := fun A B:prop => forall p:prop, (A -> B -> p) -> p.
Definition iff : prop -> prop -> prop := fun A B:prop => and (A -> B) (B -> A).
Infix <-> 805 := iff.
Theorem iff_trans : forall A B C:prop, (A <-> B) -> (B <-> C) -> (A <-> C).
aby.
Qed.
