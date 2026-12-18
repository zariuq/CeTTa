% Unsatisfiable ground set in which every clause has two literals: without
% merging duplicate literals no resolvent is shorter than two.
cnf(c1,axiom,p | q).
cnf(c2,axiom,~p | q).
cnf(c3,axiom,p | ~q).
cnf(c4,negated_conjecture,~p | ~q).
