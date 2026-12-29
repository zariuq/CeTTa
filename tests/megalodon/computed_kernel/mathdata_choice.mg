Section Choice.
Variable A:SType.
(* Parameter niChoose "416ea32884c01532bc760e9c24df68a0d213108d4ceb03f323fa882259356389" *)
Parameter niChoose : (A->prop)->A.
Axiom chooseLaw : forall P:A->prop, forall x:A, P x -> P (niChoose P).
End Choice.
Theorem chooseSet : forall P:set->prop, forall x:set, P x -> P (niChoose set P).
exact chooseLaw set.
Qed.
