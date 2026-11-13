; Rows stored as data are read back through a helper whose parameter is Atom;
; then an equation is added whose head is the head of a stored row.
(fact (likes ann tea))
(fact (likes bob (brewed coffee)))
(: field (-> Atom %Undefined%))
(= (field $x) $x)
!(match &self (fact (likes ann $what)) (field (likes ann $what)))
!(match &self (fact $row) (field $row))
(= (likes $who $what) (enjoys $who))
!(match &self (fact $row) (field $row))
!(field (likes ann tea))
