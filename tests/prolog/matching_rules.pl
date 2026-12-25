% Rules with =>, as rule/2 gives them back.
:- use_module(laws).
:- discontiguous law/3.

b(1, _) => true.
b(X, Y), X = Y => c.
b(_, _) => c, Y = 1, a(Y).
b(_, Z), var(Z) => Z = 1.
e(X), a(X), c => c, a(X).
e(X), (a(X) ; c) => c.
e(X) => a(X), !, c.
e(f(X,X)) => a(X).
e(X) => X.
a(_).
c.
first(1) => true.
first(_) => fail.
rules_m:e(X) => user:(a(X), c).

law(rule(b(_,_), R), R, [(b(1,_) => true), (b(X,Y), X = Y => c), (b(_,_) => c, Z = 1, a(Z)), (b(_,V), var(V) => V = 1)]).
law(rule(e(_), R), R, [(e(X), a(X), c => c, a(X)), (e(Y), (a(Y) ; c) => c), (e(Z) => a(Z), !, c), (e(f(U,U)) => a(U)),
                       (e(V) => call(V))]).
law(rule(rules_m:e(_), R), R, [(e(X) => user:(a(X), c))]).
law((nth_clause(b(_,_), 2, Ref), rule(b(3,4), R, Ref)), R, [(b(3,4), 3 = 4 => c)]).
law(b(1, 2), x, [x]).
law(first(1), x, [x]).
law(first(_), x, []).
law(predicate_property(b(_,_), ssu), x, [x]).

:- initialization(( check_laws(matching_rules), halt )).
