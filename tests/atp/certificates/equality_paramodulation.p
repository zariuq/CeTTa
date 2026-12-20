% Unsatisfiable under the theory of equality: replacing a by b.
cnf(same,axiom,a = b).
cnf(fact,axiom,p(a)).
cnf(goal,negated_conjecture,~p(b)).
