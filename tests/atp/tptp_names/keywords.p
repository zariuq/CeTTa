cnf(c1, axiom, let(if, match)).
cnf(c2, axiom, ~let(collapse, superpose)).
cnf(c3, axiom, empty(case, eval) | quote(chain)).
cnf(c4, axiom, ~empty(case, eval)).
cnf(c5, negated_conjecture, ~quote(unify)).
