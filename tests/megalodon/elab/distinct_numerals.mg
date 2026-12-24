Definition False : prop := forall p:prop, p.
Definition not : prop -> prop := fun A:prop => A -> False.
Prefix ~ 700 := not.
Section Eq.
Variable A:SType.
Definition eq : A->A->prop := fun x y:A => forall Q:A->A->prop, Q x y -> Q y x.
Definition neq : A->A->prop := fun x y:A => ~ eq x y.
End Eq.
Infix = 502 := eq.
Infix <> 502 := neq.
Parameter Empty : set.
(* Parameter ordsucc "9db634daee7fc36315ddda5f5f694934869921e9c5f55e8b25c91c0a07c5cbec" "65d8837d7b0172ae830bed36c8407fcd41b7d875033d2284eb2df245b42295a6" *)
Parameter ordsucc : set->set.
Notation Nat Empty ordsucc.
Axiom neq_i_sym : forall x y, x <> y -> y <> x.
Axiom neq_0_ordsucc : forall a:set, 0 <> ordsucc a.
Axiom neq_ordsucc_0 : forall a:set, ordsucc a <> 0.
Axiom ordsucc_inj_contra : forall a b:set, a <> b -> ordsucc a <> ordsucc b.
Axiom neq_1_0 : 1 <> 0.
Axiom neq_2_1 : 2 <> 1.
Axiom neq_3_1 : 3 <> 1.
Axiom neq_5_3 : 5 <> 3.
Axiom neq_7_4 : 7 <> 4.
Axiom neq_9_2 : 9 <> 2.
Axiom neq_9_8 : 9 <> 8.
Theorem differ_2_1 : 2 <> 1.
distinct.
Qed.
Theorem differ_1_2 : 1 <> 2.
distinct.
Qed.
Theorem differ_3_1 : 3 <> 1.
distinct.
Qed.
Theorem differ_1_3 : 1 <> 3.
distinct.
Qed.
Theorem differ_5_3 : 5 <> 3.
distinct.
Qed.
Theorem differ_3_5 : 3 <> 5.
distinct.
Qed.
Theorem differ_7_4 : 7 <> 4.
distinct.
Qed.
Theorem differ_4_7 : 4 <> 7.
distinct.
Qed.
Theorem differ_9_2 : 9 <> 2.
distinct.
Qed.
Theorem differ_2_9 : 2 <> 9.
distinct.
Qed.
Theorem differ_9_8 : 9 <> 8.
distinct.
Qed.
Theorem differ_8_9 : 8 <> 9.
distinct.
Qed.
Theorem differ_12_11 : 12 <> 11.
distinct.
Qed.
Theorem differ_10_11 : 10 <> 11.
distinct.
Qed.
