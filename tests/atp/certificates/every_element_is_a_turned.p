% every_element_is_a.p with the second equation written the other way round:
% factoring the two equations turns one of them.
cnf(all_a,axiom,X = a | a = Y).
cnf(b_not_a,negated_conjecture,b != a).
