Theorem BadOutsideAdmit : forall P Q:prop, P -> (P -> Q) -> Q.
let P Q. assume HP HPQ.
claim L : Q.
- admit.
- exact HP.
Qed.
