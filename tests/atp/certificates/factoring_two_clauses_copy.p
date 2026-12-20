% factoring_two_clauses.p with variable-disjoint copies of both clauses:
% renaming apart does not help; every resolvent still has two literals.
cnf(some_p,axiom,p(X) | p(Y)).
cnf(some_p_copy,axiom,p(X) | p(Y)).
cnf(not_both,negated_conjecture,~p(a) | ~p(b)).
cnf(not_both_copy,negated_conjecture,~p(a) | ~p(b)).
