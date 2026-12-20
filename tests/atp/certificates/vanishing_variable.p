% A variable of a parent that the resolvent loses: Y of the first clause and Z of the
% second are unified with each other and occur in no literal that is kept.
cnf(either,axiom,~p(X,Y) | q(X)).
cnf(fact,axiom,p(a,Z)).
cnf(goal,negated_conjecture,~q(a)).
