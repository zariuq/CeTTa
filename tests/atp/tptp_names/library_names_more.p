cnf(c1, axiom, print(a) | substitute(a)).
cnf(c2, axiom, ~print(b)).
cnf(c3, axiom, ~substitute(b)).
cnf(c4, axiom, import(evaluate)).
cnf(c5, negated_conjecture, ~import(records)).
