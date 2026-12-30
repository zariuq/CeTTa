% Constants without a syntax of their own: what kind each is, that it stays the
% same constant wherever it goes, and what is known of the kinds.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.
:- dynamic kept/1, row/1.
:- table step/1.
step(1).
step(2).

% One handle of each kind, by the type that blob/2 gives.
made(stream, S) :- open_null_stream(S).
made(mutex, M) :- mutex_create(M).
made(message_queue, Q) :- message_queue_create(Q).
made(thread, E) :- engine_create(x, true, E).
made(clause, C) :- assertz(row(1), C).
made(record, R) :- recordz(blobs, value, R).
made(trie, T) :- trie_new(T).
made(trie, T) :- step(_), current_table(user:step(_), T), !.
made(locale, L) :- locale_create(L, "C", [thousands_sep('.')]).

ended(stream, S) :- close(S).
ended(mutex, M) :- mutex_destroy(M).
ended(message_queue, Q) :- message_queue_destroy(Q).
ended(thread, E) :- engine_destroy(E).
ended(clause, C) :- erase(C).
ended(record, R) :- erase(R).
ended(trie, T) :- catch(trie_destroy(T), error(permission_error(_, _, _), _), true). % a table
ended(locale, _).

law(( made(Type, X), \+ blob(X, Type) ), Type, []).
law(( made(Type, X), ( compound(X) ; atom(X) ; number(X) ; string(X) ; callable(X) ) ), Type, []).
law(( made(Type, X), \+ ( atomic(X), ground(X), X =.. [Y], Y == X, functor(X, N, 0), N == X ) ), Type, []).
law(( made(Type, X), copy_term(f(X, _), f(Y, _)), Y \== X ), Type, []).
law(( made(Type, X), findall(X, true, [Y]), Y \== X ), Type, []).
law(( made(Type, X), retractall(kept(_)), assertz(kept(X)), \+ kept(X) ), Type, []).
law(( made(Type, X), nb_setval(blobs_kept, X), garbage_collect, nb_getval(blobs_kept, Y), Y \== X ), Type, []).
law(( made(Type, X), made(Type, Y), Type \== clause, X == Y, \+ is_trie(X) ), Type, []).
law(( trie_new(X), trie_new(Y), ( X == Y -> R = same ; R = two ) ), R, [two]).
law(( locale_create(X, "C", []), locale_create(Y, "C", []), ( X == Y -> R = same ; R = two ) ), R, [two]).

% What it stood for can be gone. The constant is still what it was, and is not released.
law(( made(Type, X), ended(Type, X), \+ ( blob(X, Type), \+ blob_released(X) ) ), Type, []).
law(( trie_new(T), trie_destroy(T), ( is_trie(T) -> R = yes ; R = no ) ), R, [no]).
law(( trie_new(T), trie_destroy(T), catch(trie_insert(T, a), error(existence_error(What, X), _), true),
      ( X == T -> R = it ; R = X ) ), What-R, [trie-it]).
law(( member(X, [a, 1, "s", f(x), [], _]), blob_released(X) ), X, []).

% A trie is no part of the database that a transaction or a snapshot can undo.
law(( trie_new(T), trie_insert(T, v, a), \+ transaction(( trie_update(T, v, b), fail )), trie_lookup(T, v, R) ), R, [b]).
law(( trie_new(T), trie_insert(T, v, a), snapshot(( trie_update(T, v, b), trie_insert(T, w, c) )),
      findall(K-V, trie_gen(T, K, V), L0), msort(L0, L) ), L, [[v-b, w-c]]).
law(( snapshot(( trie_new(T), trie_insert(T, v, a), nb_setval(blobs_made, T) )), nb_getval(blobs_made, U),
      trie_lookup(U, v, R) ), R, [a]).
law(( trie_new(T), catch(transaction(( trie_destroy(T), throw(x) )), x, true), ( is_trie(T) -> R = yes ; R = no ) ), R, [no]).

% A locale without a name.
law(( locale_create(L, "C", [thousands_sep('.'), decimal_point(',')]), locale_property(L, thousands_sep(S)),
      format(string(T), "~:d", [1234567]), set_locale(L), current_locale(Now), ( Now == L -> R = it ; R = other ),
      set_locale(default) ), S-R-T, ['.'-it-"1234567"]).
law(( locale_create(L, "C", [thousands_sep(x)]), locale_create(M, L, [decimal_point(y)]),
      locale_property(M, thousands_sep(S)), locale_property(M, decimal_point(P)) ), S-P, [x-y]).
law(( locale_create(L, "C", []), current_blob(M, locale), M == L ), x, [x]).
law(( trie_new(T), current_blob(X, trie), X == T ), x, [x]).

% The entry of a trie has an address, which no arithmetic can give.
law(( trie_new(T), trie_insert(T, f(x), v, N), is_address(N), trie_term(N, K) ), K, [f(x)]).
law(( member(X, [a, 1, 1.5, "s", f(x), [], _]), is_address(X) ), X, []).
law(( made(Type, X), is_address(X) ), Type, []).

% The types, and their place in the standard order.
law(( blob_type_property(text, P), memberchk(P, [unique, text, padding(_), gc_margin(_)]) ), P,
    [unique, text, padding(1), gc_margin(0)]).
law(( made(Type, _), \+ blob_type_property(Type, rank(_)) ), Type, []).
law(( made(A, X), made(B, Y), A \== B, blob_type_property(A, rank(M)), blob_type_property(B, rank(N)),
      compare(O, X, Y), \+ compare(O, M, N) ), A-B, []).
law(( made(A, X), compare(O, X, abc), O \== (<) ), A, []).
law(( member(T, [1, "text", nothing]), blob_type_property(T, _) ), T, []).

law(( set_blob_type(trie, gc_margin(50)), blob_type_property(trie, gc_margin(N)), set_blob_type(trie, gc_margin(0)) ),
    N, [50]).
law(set_blob_type(nothing, gc_margin(1)), x, raises(existence_error(blob_type, nothing))).
law(set_blob_type(1, gc_margin(1)), x, raises(type_error(atom, 1))).
law(set_blob_type(text, rank(3)), x, raises(domain_error(blob_type_property, rank(3)))).
law(set_blob_type(text, unique), x, raises(type_error(blob_type_property, unique))).
law(set_blob_type(text, gc_margin(-1)), x, raises(domain_error(not_less_than_zero, -1))).
law(set_blob_type(text, gc_margin(_)), x, raises(instantiation_error)).

:- initialization((check_laws(blobs), halt)).
