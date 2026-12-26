:- use_module(laws).
:- use_module(library(thread)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(yall)).
:- discontiguous law/3.

/* Goals that may run at the same time: the answers are those of running them one after the other. */
p(1, a).
p(1, b).
p(2, c).
twice(X, Y) :- Y is X*2.
result(Goal, Result, Shown) :-
    (   catch(Goal, E0, true)
    ->  ( var(E0) -> Shown = Result ; E0 = error(E, _) -> Shown = E ; Shown = E0 )
    ;   Shown = no
    ).

/* All goals have to have an answer, and one is taken of each. */
law(( member(N, [1, 2, 5]), findall(X-Y-Z, concurrent(N, [p(1, X), p(2, Y), member(Z, [u, v])], []),
     L) ), N-L, [1-[a-c-u], 2-[a-c-u], 5-[a-c-u]]).
law(( member(Gs, [[], [true, fail], [true, throw(oops)], [X = 1, X = 2], [X = 1, X = 1],
     [atom_length(_, _), true]]), result(concurrent(2, Gs, []), yes, R) ), R,
    [yes, no, oops, no, yes, instantiation_error]).
law(( member(N-Gs, [0-[true], a-[true], 1.5-[true], 2-foo, 2-_, 2-[true|_], 2-[true, _], 2-[true, 1]]),
     result(concurrent(N, Gs, []), yes, R) ), R,
    [type_error(positive_integer, 0), type_error(positive_integer, a),
     type_error(positive_integer, 1.5), type_error(list(callable), foo), instantiation_error,
     instantiation_error, instantiation_error, type_error(callable, 1)]).
law(( concurrent(2, [length(L, 2), numlist(1, 3, M), copy_term(f(A, B, A), F)], []) ), f(L, M, F, A, B),
    [f([_, _], [1, 2, 3], f(A, _, A), _, _)]).

law(( concurrent_maplist(twice, [1, 2, 3], Ys), concurrent_maplist(succ, Zs, [1, 2]),
     concurrent_maplist(plus, [1, 2], [3, 4], Us),
     concurrent_maplist([X, Y]>>( Y = X-X ), [a, b], Vs) ), [Ys, Zs, Us, Vs],
    [[[2, 4, 6], [0, 1], [4, 6], [a-a, b-b]]]).
law(( member(G-R0, [concurrent_maplist(p, [1, 2], L)-L, concurrent_maplist(p, [1], L)-L,
     concurrent_maplist(p, [1, 3], L)-L, concurrent_maplist(atom, [a, b])-yes,
     concurrent_maplist(atom, [a, 1])-yes, concurrent_maplist(atom, [])-yes,
     concurrent_maplist(p, L, [])-L, concurrent_maplist(p, [1, 2], [_])-yes,
     concurrent_maplist(plus, [1, 2], [3], _)-yes, concurrent_maplist(p, [1, 2|T], [_, _])-T]),
     findall(R0, G, Rs) ), Rs, [[[a, c]], [[a]], [], [yes], [], [yes], [[]], [], [], [[]]]).
law(( member(G, [concurrent_maplist(succ, [1, a, 3], _), concurrent_maplist(atom, foo),
     concurrent_maplist(p, foo, _), concurrent_maplist(_, [1, 2]), concurrent_maplist(1, [1, 2]),
     concurrent_maplist([X]>>throw(X), [e, e])]), result(G, yes, R) ), R,
    [type_error(integer, a), type_error(list, foo), no, instantiation_error, type_error(callable, 1),
     e]).
law(( numlist(1, 20000, L), concurrent_maplist(succ, L, M), last(M, X), sum_list(M, S) ), X-S,
    [20001-200030000]).

/* The first solver that has an answer gives it. */
law(( member(Gs, [[X = 1], [p(1, X)], [Y = 1], [fail], [throw(oops)], []]),
     result(first_solution(X, Gs, []), X-Y, R) ), R, [1-_, a-_, _-_, no, oops, no]).
law(( member(Gs-Os, [[fail, p(1, X)]-[on_fail(continue)], [throw(oops), p(2, X)]-[on_error(continue)],
     [throw(oops), fail, p(2, X)]-[on_error(continue), on_fail(continue)],
     [fail, fail]-[on_fail(continue)], [throw(oops)]-[on_error(stop)]]),
     result(first_solution(X, Gs, Os), X, R) ), R, [a, c, c, no, oops]).
law(( first_solution(f(X, Y), [( X = 1, Y = g(_) )], []) ), f(X, Y), [f(1, g(_))]).

/* A goal for the thread main. */
law(( member(G-R0, [call_in_thread(main, p(1, X))-X, call_in_thread(main, p(2, X), [])-X,
     call_in_thread(main, fail)-yes, call_in_thread(main, throw(oops))-yes, call_in_thread(main, _)-yes,
     call_in_thread(_, true)-yes, call_in_thread(no_such_thread, true)-yes,
     call_in_thread(1.5, true)-yes]), result(findall(R0, G, Rs), Rs, R) ), R,
    [[a], [c], [], oops, instantiation_error, instantiation_error,
     existence_error(thread, no_such_thread), type_error(thread, 1.5)]).

law(( member(G, [concurrent(2, [p(1, _), true], []), concurrent_maplist(p, [1, 2], _),
     concurrent_maplist(p, [1], _), first_solution(X, [p(1, X)], []), call_in_thread(main, p(1, _))]),
     call_cleanup(G, D = yes), D == yes ), x, [x, x, x, x, x]).
law(( findall(X-Y, concurrent_and(member(X, [1, 2, 3]), twice(X, Y)), L0), msort(L0, L) ), L,
    [[1-2, 2-4, 3-6]]).
law(( member(G, [concurrent_forall(member(X, [1, 2]), X > 0), concurrent_forall(fail, true),
     concurrent_forall(member(X, [1, 2]), X > 0, [threads(2)])]), ( G -> R = yes ; R = no ) ), R,
    [yes, yes, yes]).
law(( member(H, [concurrent(_, _, _), concurrent_maplist(_, _), concurrent_maplist(_, _, _),
     concurrent_maplist(_, _, _, _), first_solution(_, _, _), call_in_thread(_, _),
     call_in_thread(_, _, _), concurrent_and(_, _), concurrent_and(_, _, _), concurrent_forall(_, _),
     concurrent_forall(_, _, _)]), predicate_property(H, meta_predicate(M)) ), M,
    [concurrent(+, :, +), concurrent_maplist(1, +), concurrent_maplist(2, ?, ?),
     concurrent_maplist(3, ?, ?, ?), first_solution(-, :, +), call_in_thread(+, 0),
     call_in_thread(+, 0, :), concurrent_and(0, 0), concurrent_and(0, 0, +), concurrent_forall(0, 0),
     concurrent_forall(0, 0, +)]).

/* What each thread begins with runs now in this one. (No goal after these can use another one.) */
law(( thread_initialization(nb_setval(begun, yes)), nb_getval(begun, X) ), X, [yes]).
law(( member(G, [p(1, X), fail, throw(oops), _, 1]),
     result(findall(X, thread_initialization(G), Xs), Xs, R) ), R,
    [[a], [], oops, instantiation_error, type_error(callable, 1)]).

:- initialization(( check_laws(concurrent_goals), halt )).
