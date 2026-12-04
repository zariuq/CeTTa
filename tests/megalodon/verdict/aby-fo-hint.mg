Section S.
Variable P : set -> prop.
Variable Q : set -> prop.
Axiom H : forall x:set, P x -> Q x.
Theorem uses_fo_hint : forall a:set, P a -> Q a.
aby H.
Qed.
End S.
