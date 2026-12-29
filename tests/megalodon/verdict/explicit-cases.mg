Theorem Either : forall A B C:prop, (forall X:prop, (A -> X) -> (B -> X) -> X) -> (A -> C) -> (B -> C) -> C.
let A B C. assume h l r. exact h C l r. Qed.
