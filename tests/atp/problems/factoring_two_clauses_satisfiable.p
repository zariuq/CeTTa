% Twin of factoring_two_clauses.p: the two literals have different predicates,
% so there is nothing to factor.  Model: p true everywhere, q false everywhere.
cnf(some_p_or_q,axiom,p(X) | q(Y)).
cnf(not_both,negated_conjecture,~p(a) | ~q(b)).
