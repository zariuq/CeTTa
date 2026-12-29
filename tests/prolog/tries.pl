% Tries: maps from terms, up to the names of their variables, to values.
:- use_module(laws).

with(Keys, T) :- trie_new(T), forall(member(K-V, Keys), trie_insert(T, K, V)).

law((trie_new(T), is_trie(T)), x, [x]).
law(is_trie(_), x, []).
law(is_trie(foo), x, []).
law((trie_new(T), trie_destroy(T), is_trie(T)), x, []).
law((with([a-1, f(b)-2, "s"-3, 1.5-4, 7-5], T), findall(K-V, trie_gen(T, K, V), L), msort(L, S)), S,
    [[1.5-4, 7-5, "s"-3, a-1, f(b)-2]]).
law((with([a-1], T), trie_insert(T, a, 1)), x, []).
law((with([a-1], T), trie_insert(T, a, 2)), x, raises(permission_error(modify, trie_key, a))).
law((with([a-1], T), catch(trie_insert(T, a, 2), _, true), trie_lookup(T, a, V)), V, [1]).
law((with([a-1], T), trie_update(T, a, 2), trie_lookup(T, a, V)), V, [2]).
law((with([], T), trie_update(T, a, 2), trie_lookup(T, a, V)), V, [2]).
law((with([a-1], T), trie_delete(T, a, V), \+ trie_lookup(T, a, _)), V, [1]).
law((with([a-1], T), trie_delete(T, a, 2)), x, []).
law((with([a-1], T), trie_lookup(T, b, _)), x, []).
law((trie_new(T), trie_insert(T, a), trie_gen(T, K)), K, [a]).
law((trie_new(T), trie_insert(T, a), \+ trie_insert(T, a)), x, [x]).
law((trie_new(T), put_attr(X,k,t), trie_insert(T,f(X)), trie_destroy(T)), x, [x]).
law((trie_new(T), freeze(X,true), trie_insert(T,f(X),v),
     \+ trie_lookup(T,f(_),_), once(trie_gen(T,f(Y),v)), frozen(Y,G),
     G == freeze(Y,user:true), X \== Y, trie_destroy(T)), x, [x]).

% A key counts up to its variables, and its variables are new in every answer.
law((with([f(X, _, X)-1], T), trie_lookup(T, f(_, _, _), _)), x, []).
law((with([f(X, _, X)-1], T), trie_lookup(T, f(A, _, A), V)), V, [1]).
law((with([f(X, _, X)-1], T), trie_insert(T, f(A, _, A), 1)), x, []).
law((with([f(X, _)-1], T), trie_gen(T, K, _)), K-X, [f(_, _)-_]).
law((with([f(_)-1], T), X = f(Z), trie_lookup(T, X, V)), Z-V, [_-1]).
law((with([f(_)-1], T), trie_gen(T, f(a), V)), V, [1]).
law((with([f(a)-1, f(b)-2, g(a)-3], T), findall(X-V, trie_gen(T, f(X), V), L), msort(L, S)), S,
     [[a-1, b-2]]).
law((with([a-f(X, X)], T), trie_lookup(T, a, V)), V-X, [f(Y, Y)-_]).

law((with([a-1, b-2], T), trie_property(T, value_count(N))), N, [2]).
law((with([a-1, b-2], T), trie_delete(T, a, _), trie_property(T, value_count(N))), N, [1]).

law(trie_insert(foo, a, 1), x, raises(type_error(trie, foo))).
law(trie_insert(_, a, 1), x, raises(instantiation_error)).
law((trie_new(T), trie_destroy(T), catch(trie_insert(T, a, 1), error(E, _), true), arg(1, E, W)), W,
     [trie]).

% An enumeration keeps the keys that were there when it began.
law((with([a-1, b-2], T), findall(K, (trie_gen(T, K, _), trie_update(T, K, 9)), L), msort(L, S)), S,
     [[a, b]]).
law((with([a-1, b-2], T), forall(trie_gen(T, K, _), trie_delete(T, K, _)),
     trie_property(T, value_count(N))), N, [0]).

% A trie is changed for good.
law((with([], T), ( trie_insert(T, a, 1), fail ; true ), trie_lookup(T, a, V)), V, [1]).

:- initialization(( check_laws(tries), halt )).
