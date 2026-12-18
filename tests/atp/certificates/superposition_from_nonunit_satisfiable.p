% Twin without ~p(d).  Model: c = d, a and b distinct.
cnf(one_of,axiom,a = b | c = d).
cnf(pa,axiom,p(a)).
cnf(npb,axiom,~p(b)).
cnf(goal,negated_conjecture,p(c)).
