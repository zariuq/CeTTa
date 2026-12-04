Theorem T0 : forall P:prop, P -> P.
let P. assume HP. exact HP.
Qed.
Theorem T1 : forall P:prop, P -> P.
aby.
Qed.
Theorem T2 : forall P Q:prop, P -> Q -> P.
let P Q. assume HP HQ. exact T1 P HP.
Qed.
