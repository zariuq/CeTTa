% The direct ground rewrite is blocked by precedence. The positive
% clause needs f(Z,c) replaced by f(c,Z) before instantiating Z.
cnf(first,axiom,mark(a)).
cnf(commute,axiom,f(X,Y) = f(Y,X)).
cnf(every,axiom,p(f(Z,c))).
cnf(last,negated_conjecture,~p(f(c,a))).
