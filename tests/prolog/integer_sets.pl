:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Sets of integers, as the domains of variables have them. What a set looks like is its own affair: it
 * is made from a list or a range, and seen as one. */

set(Ns, S) :- is_list(Ns), !, list_to_fdset(Ns, S).
set(R, S) :- range_to_fdset(R, S).
/* seen(+Goal, +Set, -Range) */
seen(G, S, R) :- ( call(G) -> fdset_to_range(S, R) ; R = no ).
error_of(G, R) :- catch(( call(G) -> R = yes ; R = no ), error(R, _), true).

law(( member(X, [[], [3], [3, 1, 2, 1], [1, 3, 5], 1..3, 5..1, inf..3, 2..sup, inf..sup, 1..3 \/ 5,
     7 \/ 1..2 \/ 3..5, 4]), set(X, S), fdset_to_range(S, R), fdset_size(S, N),
     ( fdset_to_list(S, L) -> true ; L = none ), ( is_fdset(S) -> true ; L = wrong ) ), [R, N, L],
    [[1..0, 0, []], [3, 1, [3]], [1..3, 3, [1, 2, 3]], [1\/3\/5, 3, [1, 3, 5]], [1..3, 3, [1, 2, 3]],
     [1..0, 0, []], [inf..3, sup, none], [2..sup, sup, none], [inf..sup, sup, none],
     [1..3\/5, 4, [1, 2, 3, 5]], [1..5\/7, 6, [1, 2, 3, 4, 5, 7]], [4, 1, [4]]]).
law(( member(X, [[], [4], 2..9, 2..sup, inf..5, [1, 5, 9]]), set(X, S),
     ( fdset_min(S, A) -> true ; A = none ), ( fdset_max(S, B) -> true ; B = none ),
     ( fdset_singleton(S, C) -> true ; C = none ), ( empty_fdset(S) -> D = empty ; D = not ),
     ( fdset_interval(S, E, F) -> true ; E = none, F = none ) ), [A, B, C, D, E-F],
    [[none, none, none, empty, none-none], [4, 4, 4, not, 4-4], [2, 9, none, not, 2-9],
     [2, sup, none, not, 2-sup], [inf, 5, none, not, inf-5], [1, 9, none, not, none-none]]).
law(( member(X, [[1, 2, 3, 7, 8, 10], [5], 1..sup]), set(X, S), fdset_parts(S, A, B, T),
     fdset_to_range(T, R), fdset_parts(S1, A, B, T),
     ( fdset_eq(S, S1) -> E = same ; E = other ) ), [A-B, R, E],
    [[1-3, 7..8\/10, same], [5-5, 1..0, same], [1-sup, 1..0, same]]).
law(( member(X-Y, [[1, 3, 5]-[3, 4], [1, 3, 5]-[2, 4], [1, 3]-[1, 3], []-[1], 1..9-3..5, 1..sup-inf..3,
     1..2-3..4, 1..3 \/ 6..8-2..7]), set(X, S), set(Y, T), fdset_union(S, T, U),
     fdset_intersection(S, T, I), fdset_subtract(S, T, D), maplist(fdset_to_range, [U, I, D], Rs),
     findall(P, ( member(P, [fdset_disjoint, fdset_intersect, fdset_subset, fdset_eq]), call(P, S, T) ),
     Ps) ), Rs-Ps,
    [[1\/3..5, 3, 1\/5]-[fdset_intersect], [1..5, 1..0, 1\/3\/5]-[fdset_disjoint],
     [1\/3, 1\/3, 1..0]-[fdset_intersect, fdset_subset, fdset_eq],
     [1, 1..0, 1..0]-[fdset_disjoint, fdset_subset], [1..9, 3..5, 1..2\/6..9]-[fdset_intersect],
     [inf..sup, 1..3, 4..sup]-[fdset_intersect], [1..4, 1..0, 1..2]-[fdset_disjoint],
     [1..8, 2..3\/6..7, 1\/8]-[fdset_intersect]]).
law(( member(X, [[], [1, 3, 5], inf..3, 2..sup, inf..sup, 1..3 \/ 7]), set(X, S),
     fdset_complement(S, C), fdset_to_range(C, R), fdset_complement(C, S1),
     ( fdset_eq(S, S1) -> E = same ; E = other ) ), R-E,
    [inf..sup-same, inf..0\/2\/4\/6..sup-same, 4..sup-same, inf..1-same, 1..0-same,
     inf..0\/4..6\/8..sup-same]).
law(( member(N, [0, 1, 2, 3, 4, 5, 6, 9]), set([1, 3, 5, 6], S), fdset_add_element(S, N, A),
     fdset_del_element(S, N, D), fdset_to_range(A, R), fdset_to_range(D, R1),
     ( fdset_member(N, S) -> M = in ; M = out ) ), [R, R1, M],
    [[0..1\/3\/5..6, 1\/3\/5..6, out], [1\/3\/5..6, 3\/5..6, in], [1..3\/5..6, 1\/3\/5..6, out],
     [1\/3\/5..6, 1\/5..6, in], [1\/3..6, 1\/3\/5..6, out], [1\/3\/5..6, 1\/3\/6, in],
     [1\/3\/5..6, 1\/3\/5, in], [1\/3\/5..6\/9, 1\/3\/5..6, out]]).
law(( set([1, 5, 9], S), findall(X, fdset_member(X, S), L),
     maplist(set, [[1, 2], [4], [9, 10], 2..4], Ss), fdset_union(Ss, U), fdset_to_range(U, R),
     fdset_union([], E), ( empty_fdset(E) -> true ; R = wrong ) ), L-R, [[1, 5, 9]-(1..4\/9..10)]).
law(( member(A-B, [1-2, 2-1, 1-1, inf-sup, inf-3, 3-sup, sup-inf]),
     ( empty_interval(A, B) -> E = empty ; E = not ),
     ( fdset_interval(S, A, B) -> fdset_to_range(S, R) ; R = no ) ), E-R,
    [not-1..2, empty-no, not-1, not-inf..sup, not-inf..3, not-3..sup, empty-no]).
law(( member(G, [is_fdset(foo), is_fdset(_), fdset_to_range(foo, _), fdset_member(_, foo),
     ( set(1..sup, S), fdset_member(_, S) ), ( set(1..sup, S), fdset_member(7, S) ),
     ( set(1..sup, S), fdset_to_list(S, _) )]), error_of(G, R) ), R, [no, no, no, no, no, yes, no]).
law(( member(G, [list_to_fdset(_, _), list_to_fdset([1|_], _), list_to_fdset(a, _),
     range_to_fdset(foo, _), range_to_fdset(_, _), range_to_fdset(1.._, _), empty_interval(_, 1),
     fdset_singleton(_, _), fdset_singleton(_, a), fd_set(a, _)]), error_of(G, R) ), R,
    [instantiation_error, instantiation_error, type_error(list, a), domain_error(clpfd_domain, foo),
     instantiation_error, instantiation_error, instantiation_error, no, no, type_error(integer, a)]).

/* Sets and variables. */
law(( member(X-Y, [1..10-[3, 1, 15], inf..sup-[7], 1..3-[4, 5], 1..9-inf..4]), V in X, set(Y, S),
     ( V in_set S -> fd_dom(V, D), fd_set(V, S1), fdset_to_range(S1, R) ; D = no, R = no ) ), D-R,
    [1\/3-(1\/3), 7..7-7, no-no, 1..4-1..4]).
law(( set([3, 1, 5], S), findall(V, ( V in_set S, indomain(V) ), L), ( 1 in_set S -> A = in ; A = out ),
     ( 2 in_set S -> B = in ; B = out ), fd_set(7, S7), fdset_to_list(S7, L7) ), [L, A, B, L7],
    [[[1, 3, 5], in, out, [7]]]).
/* A set of many numbers, by steps of one and all at once. */
law(( numlist(1, 3000, Ns), findall(N, ( member(N, Ns), N mod 3 =\= 0 ), Ms), list_to_fdset(Ms, S),
     fdset_size(S, Size), fdset_complement(S, C), set(1..3000, All), fdset_intersection(C, All, D),
     fdset_size(D, Size1), fdset_union(S, D, U), fdset_to_range(U, R), fdset_to_list(S, Ms1),
     ( Ms == Ms1 -> true ; R = wrong ) ), [Size, Size1, R], [[2000, 1000, 1..3000]]).

:- initialization(( check_laws(integer_sets), halt )).
