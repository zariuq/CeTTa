% Superposition into a clause with two literals.
cnf(rule,axiom,f(X) = g(X)).
cnf(guarded,axiom,~q(f(a)) | r).
cnf(fact,axiom,q(g(a))).
cnf(goal,negated_conjecture,~r).
