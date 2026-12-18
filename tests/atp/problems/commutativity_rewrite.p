% Commutativity rewrites p(f(Z,c)) into p(f(c,Z)), whose sides are incomparable.
cnf(commutative,axiom,f(X,Y) = f(Y,X)).
cnf(fact,axiom,p(f(Z,c))).
cnf(goal,negated_conjecture,~p(f(c,a))).
