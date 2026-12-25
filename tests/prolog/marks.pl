% What a program can say about its predicates.
:- use_module(laws).
:- discontiguous law/3.
:- dynamic plain/1, counted/1, seen/1.
fixed(1).
plain(1).
counted(1).
seen(1).
elsewhere:own(1).
hidden(Head, A) :- ( predicate_property(Head, notrace) -> A = yes ; A = no ).
undone(G) :- catch(snapshot(G), done, true).
now(L-M) :- findall(X, plain(X), L), findall(X, counted(X), M).

% '$hide'/1 keeps a predicate out of what the tracer shows.
law((hidden(fixed(_), A), '$hide'(fixed/1), hidden(fixed(_), B), '$hide'(fixed/1), hidden(fixed(_), C)), [A, B, C], [[no, yes, yes]]).
law(('$hide'(elsewhere:own/1), hidden(elsewhere:own(_), A), hidden(elsewhere:other(_), B)), A-B, [yes-no]).
law(('$hide'((plain/1, elsewhere:two/2)), hidden(plain(_), A), assertz(elsewhere:two(1, 2)), hidden(elsewhere:two(_, _), B)), A-B, [yes-yes]).
law(('$hide'([seen/1, three//1]), hidden(seen(_), A), assertz(three(1, 2, 3)), hidden(three(_, _, _), B)), A-B, [yes-yes]).
law(('$hide'(not_there/2), hidden(not_there(_, _), A), catch(not_there(_, _), error(E, _), true)), A-E, [no-existence_error(procedure, not_there/2)]).
law(('$hide'(kept/1), assertz(kept(1)), hidden(kept(_), A), retractall(kept(_)), hidden(kept(_), B), abolish(kept/1), assertz(kept(1)), hidden(kept(_), C)), [A, B, C], [[yes, yes, no]]).
law('$hide'([]), x, [x]).
law('$hide'(atom_length/2), x, raises(permission_error(modify, static_procedure, atom_length/2))).
law('$hide'((call)/1), x, raises(permission_error(modify, static_procedure, call/1))).
law('$hide'((',')/2), x, raises(permission_error(modify, static_procedure, (',')/2))).
law('$hide'(fixed), x, raises(type_error(predicate_indicator, fixed))).
law('$hide'(1), x, raises(type_error(predicate_indicator, 1))).
law('$hide'(1/1), x, raises(type_error(atom, 1))).
law('$hide'(_/1), x, raises(instantiation_error)).
law('$hide'(fixed/_), x, raises(instantiation_error)).
law('$hide'(fixed/a), x, raises(type_error(integer, a))).
law('$hide'(f(x)/1), x, raises(type_error(atom, f(x)))).

% Changes of a predicate that '$notransact'/1 names are not undone.
law((undone((assertz(plain(2)), assertz(counted(2)))), now(A), '$notransact'(counted/1), undone((assertz(plain(2)), assertz(counted(2)))), now(B), undone((retract(plain(1)), retract(counted(1)))), now(C), undone((assertz(counted(3)), throw(done))), now(D)), [A, B, C, D], [[[1]-[1], [1]-[1, 2], [1]-[2], [1]-[2, 3]]]).
law((( transaction(( assertz(plain(5)), assertz(counted(5)), fail )) -> true ; true ), now(A)), A, [[1]-[2, 3, 5]]).
law((dynamic(elsewhere:many/1), '$notransact'([seen/1, elsewhere:many/1]), undone(( assertz(seen(2)), assertz(elsewhere:many(1)), undone(assertz(seen(3))) )), findall(X, seen(X), L), findall(X, elsewhere:many(X), M)), L-M, [[1, 2, 3]-[1]]).
law('$notransact'([]), x, [x]).
law('$notransact'(atom_length/2), x, raises(permission_error(modify, static_procedure, atom_length/2))).
law('$notransact'(fixed), x, raises(type_error(predicate_indicator, fixed))).
law('$notransact'(1/1), x, raises(type_error(atom, 1))).
law('$notransact'(_/1), x, raises(instantiation_error)).
law('$notransact'(fixed/a), x, raises(type_error(integer, a))).


:- initialization(( check_laws(marks), halt )).
