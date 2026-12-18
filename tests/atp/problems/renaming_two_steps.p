% Unsatisfiable: p is reflexive and stable under f in its first argument, so
% p(f(f(X)),X) holds.  A refutation resolves the step clause twice along one
% branch; the intermediate clause keeps the step clause's variable.
cnf(reflexive,axiom,p(X,X)).
cnf(step,axiom,~p(X,Y) | p(f(X),Y)).
cnf(goal,negated_conjecture,~p(f(f(X)),X)).
