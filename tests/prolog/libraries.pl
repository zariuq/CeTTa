% Signals to an enclosing goal, hash tables, random choices, and what
% arithmetic knows about its functions.
:- use_module(laws).
:- use_module(library(intercept)).
:- use_module(library(hashtable)).
:- use_module(library(random)).
:- use_module(library(rbtrees)).
:- discontiguous law/3.

law(intercept(send_signal(x), x, true), x, [x]).
law(intercept(send_signal(f(X)), f(Y), Y = 1), X-Y, [1-_]).
law(intercept((send_signal(a), send_signal(b)), X, (nb_setval(seen, X))), x, [x]).
law(intercept(send_signal(x), y, true), x, raises(unintercepted_signal(x))).
law(send_signal(x), x, raises(unintercepted_signal(x))).
law(send_silent_signal(x), x, [x]).
law(intercept(send_signal(x), x, fail), x, []).
law(intercept(intercept(send_signal(in(X)), in(Y), Y = 1), in(Z), Z = 2), X, [1]).
law(intercept(intercept(send_signal(out(X)), in(Y), Y = 1), out(Z), Z = 2), X, [2]).
law(intercept((member(X, [1, 2]), send_signal(s(X))), s(_), true), X, [1, 2]).
law((intercept(true, x, true), send_signal(x)), x, raises(unintercepted_signal(x))).
law((intercept(member(X, [1, 2]), x, true), catch(send_signal(x), error(E, _), true)), X-E,
    [1-unintercepted_signal(x), 2-unintercepted_signal(x)]).
law(intercept_all(X, (member(X0, [1, 2, 3]), send_signal(X0), fail ; true), X, Xs), Xs, [[]]).
law((nb_intercept_all(X, (send_signal(1), send_signal(2)), X, Xs)), Xs, [[1, 2]]).
law(intercept(send_signal(x), Y, (Y == x)), x, [x]).

fill(0, _) :- !.
fill(N, H) :- ht_put(H, N, N), N1 is N-1, fill(N1, H).
law((ht_new(H), ht_put(H, a, 1), ht_put(H, b, 2), ht_put(H, a, 3), ht_get(H, a, X), ht_size(H, N)), X-N,
    [3-2]).
law((ht_new(H), ht_get(H, a, _)), x, []).
law((ht_pairs(H, [a-1, b-2]), ht_keys(H, K0), msort(K0, K), ht_values(H, V0), msort(V0, V)), K-V,
    raises(existence_error(procedure, ht_values/2))).
law((ht_pairs(H, [a-1, b-2]), ht_del(H, a, V), ht_pairs(H, P)), V-P, [1-[b-2]]).
law((ht_pairs(H, [a-1]), ht_del(H, z, _)), x, []).
law((ht_pairs(H, [a-1]), ht_put_new(H, a, 2)), x, []).
law((ht_pairs(H, [a-1]), ht_put_new(H, b, 2), ht_get(H, b, V)), V, [2]).
law((ht_pairs(H, [a-1]), ht_update(H, a, V, W), W = f(V), ht_get(H, a, X)), X, [f(1)]).
law((ht_pairs(H, [a-1]), ht_put(H, a, W, 0, V), W = V, ht_get(H, a, X)), V-X, [1-1]).
law((ht_pairs(H, [a-1]), ht_put(H, b, W, 0, V), W = V, ht_get(H, b, X)), V-X, [0-0]).
law((ht_new(H), ht_put(H, f(_), 1), ht_get(H, f(_), _)), x, []).
law((ht_new(H), ht_put(H, _, 1)), x, raises(instantiation_error)).
law((ht_new(H), fill(500, H), ht_size(H, N), ht_get(H, 377, V)), N-V, [500-377]).
law((ht_new(H), ( ht_put(H, a, 1), fail ; true ), ht_size(H, N)), N, [0]).
law((ht_new(H), ht_is_hashtable(H)), x, [x]).
law(ht_is_hashtable(foo), x, []).

law((random_between(3, 3, X)), X, [3]).
law((random_between(3, 2, _)), x, []).
law((random_between(1, 6, X), X >= 1, X =< 6), x, [x]).
law((random_between(a, 2, _)), x, raises(type_error(integer, a))).
law((random_member(X, [a])), X, [a]).
law((random_member(_, [])), x, []).
law((random_permutation([a, b, c], P), msort(P, S)), S, [[a, b, c]]).
law((random_permutation(P, [a, b, c]), msort(P, S)), S, [[a, b, c]]).
law((random_permutation(_, _)), x, raises(instantiation_error)).
law((randset(3, 10, S), length(S, N), sort(S, T), T == S), N, [3]).
law((randseq(3, 10, S), length(S, N), sort(S, T), length(T, M)), N-M, [3-3]).
law((random_select(X, [a], R)), X-R, [a-[]]).
law((random_subseq([a, b, c], S, R), append(S, R, L), msort(L, M)), M, [[a, b, c]]).
law((set_random(seed(42)), random(1, 1000, X), set_random(seed(42)), random(1, 1000, Y), X == Y), x, [x]).
law((X is random(1)), X, [0]).
law((X is random(10), X >= 0, X < 10), x, [x]).
law((X is random_float, X > 0, X < 1), x, [x]).
law((_ is random(0)), x, raises(domain_error(not_less_than_one, 0))).
law((random(X), X > 0, X < 1), x, [x]).
law(set_random(foo(1)), x, raises(domain_error(random_option, foo(1)))).

law((evaluable_property(sin(_), P)), P, [built_in, template(sin(_), float), iso]).
law((evaluable_property(max(_, _), built_in)), x, [x]).
law((evaluable_property(pi, result(R))), R, []).
law((evaluable_property(nosuch(_), _)), x, []).
law((current_arithmetic_function(sin(_))), x, [x]).
law((current_arithmetic_function(nosuch(_))), x, []).
law((current_arithmetic_function(1)), x, raises(type_error(callable, 1))).

law((list_to_rbtree([a-1, b-2], T), rb_lookup(a, V, T)), V, [1]).
law((list_to_rbtree([b-1, a-2], T), rb_keys(T, K)), K, [[a, b]]).
law((list_to_rbtree([a-1], T), rb_insert(T, b, 2, U), rb_visit(U, P)), P, [[a-1, b-2]]).
law((list_to_rbtree([a-1, b-2], T), rb_delete(T, a, U), rb_visit(U, P)), P, [[b-2]]).
law((list_to_rbtree([a-1, b-2, c-3], T), rb_next(T, a, K, V)), K-V, [b-2]).
law((list_to_rbtree([a-1, b-2, c-3], T), rb_max(T, K, V)), K-V, [c-3]).
law((list_to_rbtree([a-1, b-2], T), rb_update(T, a, V, W, U), W = f(V), rb_visit(U, P)), P,
     [[a-f(1), b-2]]).
law((list_to_rbtree([a-1, a-2], _)), x, [x]).
law((ord_list_to_rbtree([a-1, b-2], T), rb_size(T, N)), N, [2]).

:- initialization(( check_laws(libraries), halt )).
