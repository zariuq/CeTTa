% Every element is a, by the first clause with X and Y the same; b is not a.
% A refutation under an ordering factors the two equations of the first clause.
cnf(all_a,axiom,X = a | Y = a).
cnf(b_not_a,negated_conjecture,b != a).
