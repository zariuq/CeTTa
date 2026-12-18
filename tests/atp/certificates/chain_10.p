% The chain p(a), ~p(X) | p(f(X)), ~p(f^10(a)): a proof of 10 resolution steps.
cnf(start,axiom,p(a)).
cnf(step,axiom,~p(X) | p(f(X))).
cnf(goal,negated_conjecture,~p(f(f(f(f(f(f(f(f(f(f(a)))))))))))).
