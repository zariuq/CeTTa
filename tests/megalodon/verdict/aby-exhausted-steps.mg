Definition and : prop -> prop -> prop := fun A B:prop => forall p:prop, (A -> B -> p) -> p.
Infix /\ 780 left := and.
Theorem and_comm : forall A B:prop, A /\ B -> B /\ A.
aby.
Qed.
