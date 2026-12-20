% One unit superposition, then one resolution.
cnf(rule,axiom,f(X) = g(X)).
cnf(fact,axiom,q(g(a))).
cnf(goal,negated_conjecture,~q(f(a))).
