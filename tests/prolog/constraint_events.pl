:- use_module(laws).
:- use_module(library(clp/clp_distinct)).
:- use_module(library(clp/clp_events)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Two small libraries for constraints: finite sets with all_distinct/1, and events of variables. */

list_of(Vs, Values, G, L) :- findall(Vs, ( G, each_member(Vs, Values) ), L).
each_member([], _).
each_member([X|Xs], Values) :- member(X, Values), each_member(Xs, Values).

law(( list_of([X], [-1, 0, 1, 2, 3, 5, 6], vars_in([X], [5, 0, 2, 2]), L) ), L, [[[0], [2], [5]]]).
law(( list_of([X, Y], [0, 1, 2, 3, 4], vars_in([X, Y], 1, 2), L) ), L, [[[1, 1], [1, 2], [2, 1], [2, 2]]]).
law(( list_of([X, Y, Z], [1, 2, 3], ( vars_in([X, Y, Z], [1, 2, 3]), all_distinct([X, Y, Z]) ), L) ), L,
    [[[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]]]).
law(( vars_in([X, Y], [1, 2]), vars_in([Z], [1, 2, 3]), all_distinct([X, Y, Z]) ), Z, [3]).
law(( vars_in([X, Y], [1, 2]), all_distinct([X, Y]), X = 1 ), Y, [2]).
law(( vars_in([X], [1, 2, 3]), all_distinct([1, X, 2]) ), X, [3]).
law(( member(G, [vars_in([1], [1, 2]), vars_in([5], [1, 2]), vars_in([], [1]), ( vars_in([X], [1, 2]), vars_in([X], [2, 3]), X == 2 ), ( vars_in([X, Y], [1, 2, 3]), all_distinct([X, Y]), X = Y ),
     ( vars_in([X, Y, Z], [1, 2]), all_distinct([X, Y, Z]) ), all_distinct([]), all_distinct([1, 2]), all_distinct([1, 1])]), ( G -> R = yes ; R = no ), Z = Z ), R,
    [yes, no, yes, yes, no, no, yes, yes, no]).

/* What runs at an event, in which order, and for how long. */
:- dynamic seen/1.
note(X) :- assertz(seen(X)).
notes(G, L) :- retractall(seen(_)), G, findall(X, seen(X), L).
law(( notes(( subscribe(X, e, a, user:note(1)), subscribe(X, e, b, user:note(2)), subscribe(X, f, c, user:note(3)), subscribe(X, e, d, user:note(4)),
      notify(X, e), note(-), notify(X, f), unsubscribe(X, b), note(-), notify(X, e), note(-), notify(X, g) ), L) ), L, [[4, 2, 1, -, 3, -, 4, 1, -]]).
law(( notes(( subscribe(X, e, a, user:note(1)), subscribe(X, e, a, user:note(2)), notify(X, e), unsubscribe(X, a), note(-), notify(X, e), unsubscribe(X, a), notify(X, e) ), L) ), L, [[2, 1, -, 1]]).
law(( notes(( subscribe(X, e, a, ( user:note(1), unsubscribe(X, b) )), subscribe(X, e, b, user:note(2)), notify(X, e), note(-), notify(X, e) ), L) ), L, [[2, 1, -, 1]]).
law(( notes(( subscribe(X, e, a, user:note(1)), X = Y, notify(Y, e), copy_term(Y, Z), notify(Z, e), Y = 7, notify(Y, e) ), L) ), L-X, [[1, 1]-7]).
law(( subscribe(X, e, a, user:member(Y, [1, 2])), notify(X, e) ), Y, [1, 2]).
law(( subscribe(X, e, a, fail), ( notify(X, e) -> R = yes ; R = no ) ), R, [no]).
law(( subscribe(X, e(_), a, fail), ( notify(X, e(1)) -> R = yes ; R = no ) ), R, [yes]).
law(( notify(_, e), notify(3, e), unsubscribe(_, a), unsubscribe(3, a), catch(subscribe(3, e, a, true), error(E, _), true) ), E, [uninstantiation_error(3)]).
law(( subscribe(X, e, a, user:note(1)), ( subscribe(X, e, b, fail), fail ; true ), notify(X, e) ), yes, [yes]).

:- initialization(( check_laws(constraint_events), halt )).
