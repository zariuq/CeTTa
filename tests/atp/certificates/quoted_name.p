% Quoted names in a derived clause.
cnf(either,axiom,p('A b') | q('C d')).
cnf(not_q,axiom,~q('C d')).
cnf(goal,negated_conjecture,~p('A b')).
