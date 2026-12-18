% renaming_two_steps.p with a second, variable-disjoint copy of the step
% clause: the copy supplies the renamed-apart parent the search does not make.
cnf(reflexive,axiom,p(X,X)).
cnf(step,axiom,~p(X,Y) | p(f(X),Y)).
cnf(step_copy,axiom,~p(X,Y) | p(f(X),Y)).
cnf(goal,negated_conjecture,~p(f(f(X)),X)).
