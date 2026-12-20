% Twin of renaming_two_steps.p: the goal's second argument is g(X), which no
% derivable p(f^n(t),t) matches.  A two-element model exists (f the identity,
% g the swap, p equality).
cnf(reflexive,axiom,p(X,X)).
cnf(step,axiom,~p(X,Y) | p(f(X),Y)).
cnf(goal,negated_conjecture,~p(f(f(X)),g(X))).
