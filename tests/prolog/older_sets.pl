:- use_module(laws).
:- use_module(library(oset)).
:- discontiguous law/3.

/* The older names of the operations on ordered sets. */
law(( member(S, [[], [a, b], [b, a], [a, a], [1, 1.0], a, [f(X, Y), f(X, Y)]]),
     ( oset_is(S) -> R = yes ; R = no ) ), R, [yes, yes, no, no, no, no, no]).
law(( member(A-B, [[a, c]-[b, c, d], []-[a], [a]-[], [a]-[1, f(x)], [1]-[1.0]]), oset_union(A, B, U),
     oset_int(A, B, I), oset_diff(A, B, D) ), U-I-D,
    [[a, b, c, d]-[c]-[a], [a]-[]-[], [a]-[]-[a], [1, a, f(x)]-[]-[a], [1.0, 1]-[]-[1]]).
law(( member(S, [[], [[]], [[a, b], [c], [a, d]], [[a], [a], [b]]]), oset_dunion(S, U) ), U,
    [[], [], [a, b, c, d], [a, b]]).
law(( member(S, [[], [[]], [[a, b], [b, c]], [[a], [b], [c]], [[a, b, c], [b, c], [c, d]]]),
     ( oset_dint(S, I) -> true ; I = none ) ), I, [none, [], [b], [], [c]]).
law(( member(S, [[], [a], [a, b, c], [b, a], [a, a]]), oset_power(S, P) ), P,
    [[[]], [[], [a]], [[], [a], [a, b], [a, b, c], [a, c], [b], [b, c], [c]], [[], [a], [b], [b, a]],
     [[], [a], [a, a]]]).
law(( numlist(1, 12, L), oset_power(L, P), length(P, N), sort(P, P1),
     ( P == P1 -> R = sorted ; R = not ) ), N-R, [4096-sorted]).
law(( member(S-E, [[a, c]-b, [a, c]-a, []-a, [a, b]-c, [b]-a, [a, f(_)]-f(_)]), oset_addel(S, E, A),
     oset_delel(S, E, D), length(A, N), length(D, M) ), N-M, [3-2, 2-1, 1-0, 3-2, 2-1, 3-2]).
law(( member(G, [oset_union([a], [b], [a, b]), oset_union([a], [b], [b, a]), oset_delel([a, b], b, [a]),
     oset_addel([a], b, [a]), oset_power([a], [[], [a]]), oset_power([a], [[a], []])]),
     ( G -> R = yes ; R = no ) ), R, [yes, no, yes, no, yes, no]).
law(( member(G, [oset_dint([a, b], _), oset_dint(a, _), oset_dint(_, _)]),
     catch(G, error(E, _), true) ), E, [type_error(list, a), type_error(list, a), instantiation_error]).
law(( member(G, [oset_union([a, c], [b], _), oset_power([a, b], _), oset_addel([a], b, _),
     oset_delel([a], a, _), oset_dint([[a], [b]], _)]), call_cleanup(G, D = yes) ), D,
    [yes, yes, yes, yes, yes]).

:- initialization(( check_laws(older_sets), halt )).
