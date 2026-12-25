/* library(ordsets): what each operation gives for sets, for sets that are not
 * known yet, for what is no set, and for large ones. */
:- use_module(laws).
:- use_module(library(ordsets)).
:- use_module(library(lists)).
:- use_module(library(solution_sequences)).
:- discontiguous law/3.

law(ord_union([a, c, e], [b, c, f], U), U, [[a, b, c, e, f]]).
law(ord_subtract([a, c, e], [b, c, f], D), D, [[a, e]]).
law(ord_intersection([a, c, e], [b, c, f], I), I, [[c]]).
law(ord_symdiff([a, c, e], [b, c, f], D), D, [[a, b, e, f]]).
law(ord_union([a, c, e], [b, c, f], U, New), U-New, [[a, b, c, e, f]-[b, f]]).
law(ord_intersection([a, c, e], [b, c, f], I, New), I-New, [[c]-[b, f]]).
law(ord_union([[c], [a, b], [], [b, d]], U), U, [[a, b, c, d]]).
law(ord_intersection([[a, b, c], [b, c], [c, d]], I), I, [[c]]).
law(( member(X, [a, b, c, d]), ord_add_element([b, d], X, S) ), X-S, [a-[a, b, d], b-[b, d], c-[b, c, d], d-[b, d]]).
law(( member(X, [a, b, c, d]), ord_del_element([b, d], X, S) ), X-S, [a-[b, d], b-[d], c-[b, d], d-[b]]).
law(( member(X, [a, b, c, d]), ord_memberchk(X, [b, d]) ), X, [b, d]).
law(( member(S, [[], [b], [a, c], [a, d], [a, b, c, d]]), ord_subset(S, [a, b, c]) ), S, [[], [b], [a, c]]).
law(( member(S, [[], [d], [a, d], [e]]), ord_disjoint(S, [a, b, c]) ), S, [[], [d], [e]]).

% Elements are the same only if they are identical; numbers go by value and kind.
law(ord_union([1.0], [1], U), U, [[1.0, 1]]).
law(ord_intersection([f(_)], [f(_)], I), I, [[]]).
law(ord_union([X], [X], U), X-U, [X1-[X1]]).

% Takes an element out, or puts it in where only the other set is known.
law(ord_selectchk(b, [a, b, c], S), S, [[a, c]]).
law(ord_selectchk(b, S, [a, c]), S, [[a, b, c]]).
law(ord_selectchk(d, S, [a, c]), S, [[a, c, d]]).
law(ord_selectchk(c, S, [a, c]), S, []).
law(ord_selectchk(d, [a, b, c], S), S, []).
law(ord_selectchk(X, [a, b], S), X-S, [a-[b]]).

% A first set with an open end is any set that begins like this.
law(limit(3, ord_add_element(S, b, R)), S-R, [[]-[b], [X]-[X, b], [Y, Z]-[Y, Z, b]]).
law(limit(2, ord_union([a|T], [b], U, _)), T-U, [[]-[a, b], [X]-[a, X, b]]).
law(ord_subset(S, [a, b]), S, [[]]).
law(ord_subtract(S, [], D), S-D, [X-X]).
law(ord_union([], S, U), S-U, [X-X]).

% What is no set has no rule.
law(ord_union(foo, [a], _), x, raises(existence_error(matching_rule, ordsets:ord_union(foo, [a], _)))).
law(ord_union(_, [a], _), x, raises(existence_error(matching_rule, ordsets:ord_union(_, [a], _)))).
law(ord_subtract(_, [a], _), x, raises(existence_error(matching_rule, ordsets:ord_subtract(_, [a], _)))).
law(ord_subtract(foo, [a], _), x, raises(existence_error(matching_rule, ordsets:ord_subtract(foo, [a], _)))).
law(ord_union(foo, _), x, raises(existence_error(matching_rule, ordsets:ord_union(foo, _)))).
law(ord_intersection(foo, _), x, raises(type_error(list, foo))).

% Large sets.
law(( numlist(1, 100000, A), findall(X, ( member(Y, A), X is 2 * Y ), B), ord_union(A, B, U), length(U, L),
      ord_subtract(U, B, D), length(D, M), ord_symdiff(A, B, S), length(S, N), ord_intersection(A, B, I), length(I, K) ),
    L/M/N/K, [150000/50000/100000/50000]).
law(( findall([X, Y], ( between(1, 50000, X), Y is X + 1 ), Sets), ord_union(Sets, U), length(U, N) ), N, [50001]).
law(( X = f(X), Y = f(f(Y)), ord_union([X], [Y], U), length(U, N) ), N, [1]).

law(ord_range([a, b, c, d, e], b, d, L), L, [[b, c, d]]).
law(ord_range([1, 2.0, 3, a, f(x)], 2, f(a), L), L, [[3, a]]).
law(ord_range([a, b, c], c, a, L), L, [[]]).
law(ord_range(foo, a, b, _), x, raises(existence_error(matching_rule, ordsets:ord_range(foo, a, b, _)))).
law(ord_range(_, a, b, _), x, raises(existence_error(matching_rule, ordsets:ord_range(_, a, b, _)))).

:- initialization(( check_laws(ordered_sets), halt )).
