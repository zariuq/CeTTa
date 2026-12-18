% Twin: f(a,b) has no argument c.
cnf(commutative,axiom,f(X,Y) = f(Y,X)).
cnf(fact,axiom,p(f(Z,c))).
cnf(goal,negated_conjecture,~p(f(a,b))).
