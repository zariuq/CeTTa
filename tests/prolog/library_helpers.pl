% Predicates of the system that libraries call for speed: lists of characters,
% steps through a list, compounds filled with one value, insertion into a tree.
:- use_module(laws).
:- use_module(library(assoc)).
:- use_module(library(apply)).
:- use_module(library(lists)).
:- discontiguous law/3.

law(( member(X, [a, ab, '', 1, "a", [], _]), '$is_char'(X) ), X, [a]).
law(( member(X, [0, 0'a, -1, 0x10ffff, 0x110000, a, 1.0, _]), '$is_char_code'(X) ), X, [0, 0'a, 0x10ffff]).
law('$is_char_list'([a, b], N), N, [2]).
law('$is_char_list'([], N), N, [0]).
law('$is_char_list'([a, b], 3), x, []).
law(( member(L, [[a|_], _, [a, _], [ab], foo, [0'a], "ab", [a|b]]), '$is_char_list'(L, _) ), L, []).
law('$is_code_list'([0'a, 0], N), N, [2]).
law(( member(L, [[0'a|_], _, [0'a, _], [-1], [a], [0'a|0'b], `ab`]), '$is_code_list'(L, _) ), L, [`ab`]).
law(( length(L, 200000), maplist(=(a), L), '$is_char_list'(L, N) ), N, [200000]).
law(( L = [a|L], '$is_char_list'(L, _) ), x, []).

law('$seek_list'(1, [a, b, c], Left, Rest), Left-Rest, [0-[b, c]]).
law('$seek_list'(5, [a, b, c], Left, Rest), Left-Rest, [2-[]]).
law('$seek_list'(5, [a, b|T], Left, Rest), T-Left-Rest, [T-3-T]).
law('$seek_list'(2, [a|b], Left, Rest), Left-Rest, [1-b]).
law('$seek_list'(-1, [a], Left, Rest), Left-Rest, [-1-[a]]).
law('$seek_list'(2, [a, b, c], 1, _), x, []).
law('$seek_list'(_, [a], _, _), x, raises(instantiation_error)).
law('$seek_list'(a, [a], _, _), x, raises(type_error(integer, a))).

law('$filled_array'(A, f, 3, x), A, [f(x, x, x)]).
law(( '$filled_array'(A, f, 0, x), compound_name_arity(A, N, I) ), N/I, [f/0]).
law('$filled_array'(A, f, 2, X), A-X, [f(X, X)-X]).
law('$filled_array'(f(X, Y), f, 2, y), X-Y, [y-y]).
law(( member(A, [foo, g(_, _), f(1, 2), f(_)]), '$filled_array'(A, f, 2, _) ), A, []).
law('$filled_array'(_, _, 2, x), x, raises(instantiation_error)).
law('$filled_array'(_, 1, 2, x), x, raises(type_error(atom, 1))).
law('$filled_array'(_, f, _, x), x, raises(instantiation_error)).
law('$filled_array'(_, f, a, x), x, raises(type_error(integer, a))).
law('$filled_array'(_, f, -1, x), x, raises(domain_error(not_less_than_zero, -1))).

law('$term_size'(f(a), _, S), S, [2]).
law('$term_size'(f(a), 2, S), S, [2]).
law('$term_size'(f(a), 1, S), S, []).
law('$term_size'(_, 0, S), S, [0]).
law('$term_size'(f(a), a, _), x, raises(type_error(integer, a))).
law('$term_size'(f(a), -1, _), x, raises(domain_error(not_less_than_zero, -1))).

law('$get_dict_ex'(a, _{a:1, b:2}, V), V, [1]).
law('$get_dict_ex'(K, _{a:1, b:2}, V), K-V, [a-1, b-2]).
law('$get_dict_ex'(a, _{a:1}, 2), x, []).
law('$get_dict_ex'(c, d{a:1}, _), x, raises(existence_error(key, c, d{a:1}))).
law(( member(K, [f(x), "a", 1.5]), '$get_dict_ex'(K, _{a:1}, _) ), K, []).
law('$get_dict_ex'(a, foo, _), x, []).

inserted(N, T) :- numlist(1, N, L), foldl([I, T0, T1]>>( K is (I*7919) mod 1009, '$btree_avl_put'(K, T0, I, T1) ), L, t, T).
law('$btree_avl_put'(a, t, 1, T), T, [t(a, 1, -, t, t)]).
law(( inserted(300, T), is_assoc(T), assoc_to_keys(T, Ks), length(Ks, N), get_assoc(856, T, V) ), N-V, [300-1]).
law(( inserted(40, T), numlist(1, 40, L), foldl([I, T0, T1]>>( K is (I*7919) mod 1009, put_assoc(K, T0, I, T1) ), L, t, T2), T == T2 ), same, [same]).
law(( member(T, [_, foo, t(b, 1, x, t, t), t(b, 1, <, t, t), t(b, 1, <, foo, t), t(b, 1, 2)]), '$btree_avl_put'(a, T, 1, _) ), T, []).

:- initialization(( check_laws(library_helpers), halt )).
