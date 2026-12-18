% Satisfiable: p(X,Y) iff X and Y are the same term.  Resolving the two
% clauses needs X = f(X), which has no finite solution: a unifier without the
% occurs check would refute this satisfiable set.
cnf(diagonal,axiom,p(X,X)).
cnf(goal,negated_conjecture,~p(Y,f(Y))).
