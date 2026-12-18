% Twin without the goal.  Model: r true.
cnf(rule,axiom,f(X) = g(X)).
cnf(guarded,axiom,~q(f(a)) | r).
cnf(fact,negated_conjecture,q(g(a))).
