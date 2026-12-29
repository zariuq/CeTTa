Theorem Keep : forall P:prop, P -> P.
let P. assume H. exact H. Qed.
Theorem OpenCase : forall Q:prop, Q -> Q -> Q.
let Q. assume H K.
cases H: a: Q, b: Q | c: Q.
exact H. Qed.
Theorem Later : forall P Q:prop, P -> Q -> P.
let P Q. assume H K. exact H. Qed.
