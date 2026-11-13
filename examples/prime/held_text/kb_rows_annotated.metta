; The knowledge base of kb_rows with the helper's parameter annotated with
; the experimental data annotation (working name HeldData).
(fact (likes ann tea))
(fact (likes bob (brewed coffee)))
(: field (-> HeldData %Undefined%))
(= (field $x) $x)
!(match &self (fact (likes ann $what)) (field (likes ann $what)))
!(match &self (fact $row) (field $row))
(= (likes $who $what) (enjoys $who))
!(match &self (fact $row) (field $row))
!(field (likes ann tea))
