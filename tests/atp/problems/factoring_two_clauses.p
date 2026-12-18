% Unsatisfiable: every binary resolvent of two two-literal clauses has two
% literals, so no refutation exists without factoring.
cnf(some_p,axiom,p(X) | p(Y)).
cnf(not_both,negated_conjecture,~p(a) | ~p(b)).
