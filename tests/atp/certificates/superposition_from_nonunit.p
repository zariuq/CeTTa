% Superposition from a clause with two equations: either case contradicts.
cnf(one_of,axiom,a = b | c = d).
cnf(pa,axiom,p(a)).
cnf(npb,axiom,~p(b)).
cnf(pc,axiom,p(c)).
cnf(goal,negated_conjecture,~p(d)).
