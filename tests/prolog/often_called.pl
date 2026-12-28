% A call gives the same answers however often it was made before, though a system may compile what is
% called often. Each goal here runs once, then a hundred times, and then once more.
:- use_module(laws).
:- use_module(often).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.
:- dynamic changing/2.

% Clauses told apart by an argument, a guard or a cut, and some that are not
fib(0, 0). fib(1, 1).
fib(N, F) :- N > 1, A is N-1, B is N-2, fib(A, X), fib(B, Y), F is X+Y.
sign(N, neg) :- N < 0, !.
sign(0, zero) :- !.
sign(_, pos).
sorts(X, small) :- X < 10.
sorts(X, even) :- 0 is X mod 2.
sorts(X, large) :- X > 100.
law(often(F, fib(12, F), L), L, [[144]]).
law(( member(N, [-3, 0, 8]), often(S, sign(N, S), L) ), L, [[neg], [zero], [pos]]).
law(( member(N, [3, 4, 11, 12, 102, 103]), often(S, sorts(N, S), L) ), N-L,
    [3-[small], 4-[small, even], 11-[], 12-[even], 102-[even, large], 103-[large]]).
law(often(yes, sign(-3, pos), L), L, [[yes]]).
law(often(yes, sorts(12, large), L), L, [[]]).
law(often(X, sorts(X, small), L), L, [[error(instantiation_error)]]).

% One variable for two results
halves(a, b) :- !.
halves(c, c).
ends(N, a, b) :- N > 0, !.
ends(_, c, c).
law(often(Z, halves(Z, Z), L), L, [[c]]).
law(often(X-Y, halves(X, Y), L), L, [[a-b]]).
law(often(Z, ends(1, Z, Z), L), L, [[c]]).
law(often(X-Y, ends(0, X, Y), L), L, [[c-c]]).
law(often(Y, ends(1, Y, f(Y)), L), L, [[]]).

% Conditions: a goal that fails in one lets the other branch go on, and only its first answer counts.
among(X, [X|_]).
among(X, [_|T]) :- among(X, T).
asks(X, L, R) :- ( among(X, L) -> R = yes ; R = no ).
asks_not(X, L, R) :- ( \+ among(X, L) -> R = absent ; R = there ).
finds(L, R) :- ( among(X, L), X > 2 -> R = X ; R = none ).
both_in(X, Y, L, R) :- ( among(X, L), among(Y, L) -> R = both ; among(X, L) -> R = first ; R = no ).
picks(X, R) :- ( X > 5 -> ( X > 7 -> R = c ; R = b ) ; X =:= 3 -> R = three ; R = a ).
only_if(X, R) :- ( X > 2 -> R = X ).
law(( member(X, [1, 3, 9]), often(R, asks(X, [1, 2, 3], R), L) ), L, [[yes], [yes], [no]]).
law(( member(X, [1, 9]), often(R, asks_not(X, [1, 2, 3], R), L) ), L, [[there], [absent]]).
law(( member(Xs, [[1, 2, 3, 4], [1, 2], []]), often(R, finds(Xs, R), L) ), L, [[3], [none], [none]]).
law(( member(X-Y, [1-3, 1-9, 9-1]), often(R, both_in(X, Y, [1, 2, 3], R), L) ), L, [[both], [first], [no]]).
law(( member(X, [1, 3, 6, 8]), often(R, picks(X, R), L) ), L, [[a], [three], [b], [c]]).
law(( member(X, [1, 3]), often(R, only_if(X, R), L) ), L, [[], [3]]).
law(often(X, among(X, [a, b]), L), L, [[a, b]]).
law(often(yes, among(a, [a, b, a]), L), L, [[yes, yes]]).

% What a value is, a variable without a value, and a value that the text of the clause gives
tested(X, integer) :- integer(X).
tested(X, number) :- number(X).
tested(X, float) :- float(X).
tested(X, atom) :- atom(X).
tested(X, atomic) :- atomic(X).
tested(X, compound) :- compound(X).
tested(X, callable) :- callable(X).
tested(X, var) :- var(X).
tested(X, nonvar) :- nonvar(X).
one_kind(X, Test, R) :- ( test(Test, X) -> R = yes ; R = no ).
test(integer, X) :- integer(X).
test(number, X) :- number(X).
test(float, X) :- float(X).
test(atom, X) :- atom(X).
test(atomic, X) :- atomic(X).
test(compound, X) :- compound(X).
test(callable, X) :- callable(X).
test(var, X) :- var(X).
test(nonvar, X) :- nonvar(X).
kinds_of(1, [K1, K2, K3]) :- kind_of(5, K1), kind_of(a, K2), kind_of([], K3).
kinds_of(2, [K1, K2, K3]) :- kind_of([a], K1), kind_of(f(_), K2), kind_of(_, K3).
kinds_of(3, [K1, K2]) :- X = [], Y is 2+3, ( atom(X) -> K1 = name ; K1 = none ), ( integer(Y) -> K2 = whole ; K2 = none ).
kind_of(X, K) :- ( var(X) -> K = variable ; integer(X) -> K = whole ; atom(X) -> K = name ; atomic(X) -> K = other ; K = term ).
law(( member(X, [7, -3, 4611686018427387904, 9223372036854775807, 18446744073709551616, a, [], '[]', '', [a], f(x), "s", 1.5]),
      findall(T, ( member(T, [integer, number, float, atom, atomic, compound, callable, var, nonvar]),
                   often(R, one_kind(X, T, R), [yes]) ), Ts), often(T2, tested(X, T2), All) ), X-Ts-All,
    [7-[integer, number, atomic, nonvar]-[integer, number, atomic, nonvar],
     (-3)-[integer, number, atomic, nonvar]-[integer, number, atomic, nonvar],
     4611686018427387904-[integer, number, atomic, nonvar]-[integer, number, atomic, nonvar],
     9223372036854775807-[integer, number, atomic, nonvar]-[integer, number, atomic, nonvar],
     18446744073709551616-[integer, number, atomic, nonvar]-[integer, number, atomic, nonvar],
     a-[atom, atomic, callable, nonvar]-[atom, atomic, callable, nonvar], []-[atomic, nonvar]-[atomic, nonvar],
     '[]'-[atom, atomic, callable, nonvar]-[atom, atomic, callable, nonvar],
     ''-[atom, atomic, callable, nonvar]-[atom, atomic, callable, nonvar],
     [a]-[compound, callable, nonvar]-[compound, callable, nonvar], f(x)-[compound, callable, nonvar]-[compound, callable, nonvar],
     "s"-[atomic, nonvar]-[atomic, nonvar], 1.5-[number, float, atomic, nonvar]-[number, float, atomic, nonvar]]).
law(( member(N, [1, 2, 3]), often(Ks, kinds_of(N, Ks), L) ), L, [[[whole, name, other]], [[term, term, variable]], [[none, whole]]]).
law(often(K, kind_of(_, K), L), L, [[variable]]).
law(often(T, tested(_, T), L), L, [[var]]).
% A type test that comes first in a clause can tell already that the clause leaves no alternative.
size(X, N) :- integer(X), N = X.
size(X, N) :- atom(X), N = 1.
size(X, N) :- compound(X), N = 2.
late(X, N) :- X = X, integer(X), N = X.
late(X, N) :- X = X, atom(X), N = 1.
result(_, N) :- N = 1.
result(_, N) :- nonvar(N), N = 2.
law(forall(member(G, [size(5, _), size(a, _), size(f(a), _), late(5, _), late(a, _), result(5, _), result(5, 1), result(5, 2)]),
           often(O, order(G, O), [_])), same, [same]).
law(( member(G, [size(f(a), _), late(5, _), late(a, _), result(5, _)]), often(O, order(G, O), [L]) ), G-L,
    [size(f(a), _)-[cleanup, answer], late(5, _)-[answer, cleanup], late(a, _)-[cleanup, answer], result(5, _)-[answer, cleanup]]).

% Patterns that end with something unusual, or are very long
ends_in(f(1.5), float).
ends_in(g(a, "s"), text).
ends_in(h(1r3), ratio).
ends_in(k(18446744073709551616), large).
ends_in([x, y|2.5], tail).
ends_in(X, other) :- atom(X).
long([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], N) :- !, N = 25.
long(_, other).
law(( member(X, [f(1.5), f(2.5), f(1), g(a, "s"), g(a, "t"), g(a, s), h(1r3), h(1), k(18446744073709551616), k(1), [x, y|2.5], [x, y], x]),
      often(K, ends_in(X, K), L) ), X-L,
    [f(1.5)-[float], f(2.5)-[], f(1)-[], g(a, "s")-[text], g(a, "t")-[], g(a, s)-[], h(1r3)-[ratio], h(1)-[],
     k(18446744073709551616)-[large], k(1)-[], [x, y|2.5]-[tail], [x, y]-[], x-[other]]).
law(( member(N-Last, [25-25, 25-26, 24-24, 26-26]), M is N-1, numlist(1, M, Front), append(Front, [Last], Xs), often(R, long(Xs, R), L) ),
    L, [[25], [other], [other], [other]]).
law(often(R, matches_inside(p(1.5, 2), R), L), L, [[no]]).
matches_inside(P, R) :- ( P = p(_, 1.5) -> R = yes ; P = p(2.5, _) -> R = first ; R = no ).

% What a negation or a condition binds is free again afterwards, and a variable can have a value on one
% of two ways only.
free_again(N, R) :- \+ ( N > 5, X = 1, X > 3 ), ( X = 2 -> R = two ; R = other(X) ).
free_after_test(N, R) :- ( X = N, X > 5 -> R = large(X) ; X = small -> R = X ).
one_way(N, R) :- ( N > 0 -> X = N ; true ), R = f(X).
other_way(N, X, Y) :- ( N > 0 -> X = N ; Y = N ).
both_ways(N, R) :- ( N > 0 -> X = N, Y = 1 ; Y = 2, X = zero ), R = X-Y.
joined_later(N, R) :- D = R, ( N > 0 -> E is N*2, D = E ; D = none ).
joined_first(N, R) :- X = Y, ( N > 0 -> Y = N ; X = zero ), R = f(X, Y).
one_and_the_same(N, R) :- X = Y, X = N, ( Y = 1 -> R = one ; R = other(Y) ).
law(( member(N, [1, 9]), often(R, free_again(N, R), L) ), L, [[two], [two]]).
law(( member(N, [1, 9]), often(R, free_after_test(N, R), L) ), L, [[small], [large(9)]]).
law(( member(N, [1, 0]), often(R, one_way(N, R), L) ), L, [[f(1)], [f(_)]]).
law(( member(N, [1, 0]), often(X-Y, other_way(N, X, Y), L) ), L, [[1-_], [_-0]]).
law(( member(N, [1, 0]), often(R, both_ways(N, R), L) ), L, [[1-1], [zero-2]]).
law(( member(N, [4, 0]), often(R, joined_later(N, R), L) ), L, [[8], [none]]).
law(( member(N, [4, 0]), often(R, joined_first(N, R), L) ), L, [[f(4, 4)], [f(zero, zero)]]).
law(( member(N, [1, 4]), often(R, one_and_the_same(N, R), L) ), L, [[one], [other(4)]]).

% Numbers beyond a machine word, signs, and what is no whole number
product(0, 1) :- !.
product(N, F) :- M is N-1, product(M, G), F is N*G.
doubled(0, X, X) :- !.
doubled(N, X, Y) :- M is N-1, Z is X+X, doubled(M, Z, Y).
sums(X, Y, S, D, P) :- S is X+Y, D is X-Y, P is X*Y.
rests(X, Y, M, R) :- M is X mod Y, R is X rem Y.
law(( member(N, [5, 20, 21, 30]), often(F, product(N, F), L) ), L,
    [[120], [2432902008176640000], [51090942171709440000], [265252859812191058636308480000000]]).
law(( member(N, [61, 62, 63, 64]), often(Y, doubled(N, 1, Y), L) ), L,
    [[2305843009213693952], [4611686018427387904], [9223372036854775808], [18446744073709551616]]).
law(often(f(S, D, P), sums(9223372036854775807, 1, S, D, P), L), L,
    [[f(9223372036854775808, 9223372036854775806, 9223372036854775807)]]).
law(often(f(S, D, P), sums(-9223372036854775808, -1, S, D, P), L), L,
    [[f(-9223372036854775809, -9223372036854775807, 9223372036854775808)]]).
law(often(f(S, D, P), sums(1.5, 2, S, D, P), L), L, [[f(3.5, -0.5, 3.0)]]).
law(( member(X-Y, [7-3, -7-3, 7-(-3), -7-(-3)]), often(M-R, rests(X, Y, M, R), L) ), L,
    [[1-1], [2-(-1)], [-2-1], [-1-(-1)]]).
law(often(M, rests(1, 0, M, _), L), L, [[error(evaluation_error(zero_divisor))]]).
law(often(S, sums(a, 1, S, _, _), L), L, [[error(type_error(evaluable, a/0))]]).
law(( often(S, sums(6, 1, S, _, _), A), often(S, sums(6.0, 1, S, _, _), B) ), A-B, [[7]-[7.0]]).
% Numbers at the end of what fits in a word with a mark, in heads, in terms and as results
edge(1152921504606846976, 60) :- !.
edge(2305843009213693951, before_61) :- !.
edge(2305843009213693952, 61) :- !.
edge(-2305843009213693952, minus_61) :- !.
edge(-2305843009213693953, after_minus_61) :- !.
edge(9223372036854775807, before_63) :- !.
edge(-9223372036854775808, minus_63) :- !.
edge(f(2305843009213693952), in_f(61)) :- !.
edge(f(-9223372036854775808), in_f(minus_63)) :- !.
edge(_, none).
law(( member(N, [1152921504606846976, 1152921504606846977, 2305843009213693951, 2305843009213693952, -2305843009213693952,
                 -2305843009213693953, 9223372036854775807, 9223372036854775808, -9223372036854775808,
                 f(2305843009213693952), f(-9223372036854775808), f(0)]),
      often(E, edge(N, E), L) ), L,
    [[60], [none], [before_61], [61], [minus_61], [after_minus_61], [before_63], [none], [minus_63], [in_f(61)],
     [in_f(minus_63)], [none]]).
made(N, R) :- ( N > 0 -> X = 2305843009213693952, R = [X, N] ; Y is 9223372036854775807, R = g(Y, 9223372036854775807) ).
next_to(N, A, B, f(A, B)) :- A is N+1, B is N-1.
law(( member(N, [1, 0]), often(R, made(N, R), L) ), L,
    [[[2305843009213693952, 1]], [g(9223372036854775807, 9223372036854775807)]]).
law(( member(N, [2305843009213693951, -2305843009213693952, 9223372036854775807, -9223372036854775808]),
      often(F, next_to(N, _, _, F), L) ), L,
    [[f(2305843009213693952, 2305843009213693950)], [f(-2305843009213693951, -2305843009213693953)],
     [f(9223372036854775808, 9223372036854775806)], [f(-9223372036854775807, -9223372036854775809)]]).

same(X, X, same) :- !.
same(X, Y, R) :- ( X =:= Y -> R = equal ; R = different ).
law(( member(X-Y, [1-1, 1-1.0, 1-2]), often(R, same(X, Y, R), L) ), L, [[same], [equal], [different]]).

% Items one after the other: what follows the last one is no item, which only a call tells. The first
% argument is a number at first and then a term.
items([]) --> [].
items([I|Is]) --> item(I), items(Is).
item(W) --> [w], letters(W).
item(n(N)) --> digit(N).
letters([L|Ls]) --> [L], { letter(L) }, letters(Ls).
letters([]) --> [e].
letter(a).
letter(b).
digit(N) --> [N], { integer(N), N >= 0 }.
total(L, T) --> [+], !, digit(D), total(L+D, T).
total(T, T) --> [].
law(( member(S, [[], [w, a, b, e], [w, e, 7, w, a, e, 0], [w, a], [w, c, e], [7, -1], [x]]), often(Is, phrase(items(Is), S), L) ), S-L,
    [[]-[[]], [w, a, b, e]-[[[a, b]]], [w, e, 7, w, a, e, 0]-[[[], n(7), [a], n(0)]], [w, a]-[], [w, c, e]-[], [7, -1]-[],
     [x]-[]]).
law(often(Is-R, phrase(items(Is), [w, a, e, 1, x], R), L), L, [[[]-[w, a, e, 1, x], [[a]]-[1, x], [[a], n(1)]-[x]]]).
law(( member(S, [[1], [1, +, 2, +, 3], [1, +]]), often(T, phrase(( digit(D), total(D, T) ), S), L) ), S-L,
    [[1]-[1], [1, +, 2, +, 3]-[1+2+3], [1, +]-[]]).
law(( member(G, [items(_, [w, a, e, 1], []), items(_, [], []), total(1, _, [+, 2], []), item(_, [w, e], [])]), often(O, order(G, O), [L]) ),
    L, [[answer, cleanup], [answer, cleanup], [cleanup, answer], [answer, cleanup]]).
% A later clause has no answer yet when the call is made. When the search comes back to it, it can have one.
:- dynamic([given_later/1, given_deeper/1]).
later(1).
later(X) :- given_later(X).
deeper(one, 1).
deeper(two, N) :- given(N), N > 0.
given(X) :- given_deeper(X).
law(( often(1, once(later(1)), _), retractall(given_later(_)), findall(X, ( later(X), ( X == 1 -> assertz(given_later(2)) ; true ) ), L) ),
    L, [[1, 2]]).
law(( often(x, once(deeper(_, _)), _), retractall(given_deeper(_)),
      findall(W-X, ( deeper(W, X), ( W == one -> assertz(given_deeper(2)) ; true ) ), L) ), L, [[one-1, two-2]]).
:- dynamic given_for/2.
for(_, 1).
for(K, X) :- given_for(K, X).
law(( retractall(given_for(_, _)), assertz(given_for(other, 9)), often(X, for(k, X), A),
      findall(X, ( for(k, X), ( X == 1 -> assertz(given_for(k, 2)) ; true ) ), L) ), A-L, [[1]-[1, 2]]).
% A static predicate becomes dynamic.
turns(_, 1).
turns(K, X) :- was_static(K, X).
was_static(other, 5).
law(( often(X, turns(k, X), A), dynamic(was_static/2),
      findall(X, ( turns(k, X), ( X == 1 -> assertz(was_static(k, 2)) ; true ) ), L) ), A-L, [[1]-[1, 2]]).
% The later clause would go on for ever, and only the first answer is asked for.
endless_later(X, first) :- X > 0.
endless_later(X, second) :- goes_on(X).
goes_on(X) :- Y is X+1, goes_on(Y).
law(often(R, once(endless_later(1, R)), L), L, [[first]]).

% Terms, names that look alike, texts, and what the results are made of
turned([], []).
turned([X|Xs], Ys) :- turned(Xs, Zs), joined(Zs, [X], Ys).
joined([], Ys, Ys).
joined([X|Xs], Ys, [X|Zs]) :- joined(Xs, Ys, Zs).
mirrored(leaf, leaf).
mirrored(node(A, X, B), node(C, X, D)) :- mirrored(A, D), mirrored(B, C).
kind([], empty_list) :- !.
kind('[]', name) :- !.
kind([_|_], list) :- !.
kind(f(X, X), twice(X)) :- !.
kind(f(_), one) :- !.
kind(X, other(X)).
divides(D, N, R) :- ( 0 is N mod D -> R = yes ; R = no ).
greatest(X, 0, X) :- !.
greatest(X, Y, G) :- Z is X mod Y, greatest(Y, Z, G).
law(( member(D-N, [3-12, 5-12, (-3)-7, 3-(-9)]), often(R, divides(D, N, R), L) ), L, [[yes], [no], [no], [yes]]).
law(often(yes, divides(0, 7, _), L), L, [[error(evaluation_error(zero_divisor))]]).
law(( member(X-Y, [12-18, 17-5, 0-7]), often(G, greatest(X, Y, G), L) ), L, [[6], [1], [7]]).

law(often(R, turned([1, a, [2], f(b)], R), L), L, [[[f(b), [2], a, 1]]]).
law(often(R, turned([X, 1, X], R), L), L, [[[A, 1, A]]]).
law(often(X-Y, joined(X, Y, [1, 2]), L), L, [[[]-[1, 2], [1]-[2], [1, 2]-[]]]).
law(often(T, mirrored(node(node(leaf, 1, leaf), 2, leaf), T), L), L,
    [[node(leaf, 2, node(leaf, 1, leaf))]]).
law(( member(X, [[], '[]', [1], f(1, 1), f(1, 2), f(3), "ab", 1.0, 1r3, a]), often(K, kind(X, K), L) ), L,
    [[empty_list], [name], [list], [twice(1)], [other(f(1, 2))], [one], [other("ab")], [other(1.0)],
     [other(1r3)], [other(a)]]).
law(( often(Ys, turned_fast([1, 2], [], Ys), _), numlist(1, 100000, Xs), turned_fast(Xs, [], Zs),
     Zs = [F|_], length(Zs, N) ), F-N, [100000-100000]).
turned_fast([], Ys, Ys).
turned_fast([X|Xs], Ys, Zs) :- turned_fast(Xs, [X|Ys], Zs).
law(( often(N, down(3, N), _), down(1000000, R) ), R, [done]).
down(0, done) :- !.
down(N, R) :- M is N-1, down(M, R).
law(( often(N, deep(3, N), _), deep(300000, S) ), S, [300000]).
deep(0, 0) :- !.
deep(N, S) :- M is N-1, deep(M, T), S is T+1.

% A part of an argument that is in a result is the same term, not one like it.
passed([], Ys, Ys).
passed([X|Xs], Ys, [X|Zs]) :- passed(Xs, Ys, Zs).
part(pair(X, _), 1, X).
part(pair(_, Y), 2, Y).
wrapped(X, w(X, new(X))).
law(( T = f(x), length(Long, 300), maplist(=(T), Long),
      often(Same, ( passed(Long, T, [X, Y|_]), ( same_term(X, T), same_term(Y, T) -> Same = yes ; Same = no ) ), L) ), L, [[yes]]).
law(( T = [a, b, c], often(Same, ( passed([1, 2], T, [_, _|R]), ( same_term(R, T) -> Same = yes ; Same = no ) ), L) ), L, [[yes]]).
law(( T = f(x), U = g(T), member(N-W, [1-T, 2-U]), often(Same, ( part(pair(T, U), N, P), ( same_term(P, W) -> Same = yes ; Same = no ) ), L) ),
    N-L, [1-[yes], 2-[yes]]).
law(( T = f(x), often(Same, ( wrapped(T, w(A, new(B))), ( same_term(A, B), same_term(A, T) -> Same = yes ; Same = no ) ), L) ), L, [[yes]]).

% What a call only hands on can be anything: a variable that gets its value later or never, a number of
% another kind, a text. Where it looks at such a part, that counts.
first_is_a([a|_], yes) :- !.
first_is_a(_, no).
kinds([], []).
kinds([X|Xs], [K|Ks]) :- kind_of(X, K), kinds(Xs, Ks).
law(often(Zs, joined([X, 1.5, "s", 1r3, 18446744073709551616], [X, _|_], Zs), L), L,
    [[[A, 1.5, "s", 1r3, 18446744073709551616, A, _|_]]]).
law(( often(_, wrapped(1, _), _), wrapped(X, W), wrapped(f(X, Y), V), X = 3, Y = X ), W-V,
    [w(3, new(3))-w(f(3, 3), new(f(3, 3)))]).
law(( member(P, [[_, 1], [a], [b], [1.5], ["a"], [_|_]]), often(P-R, first_is_a(P, R), L) ), L,
    [[[a, 1]-yes], [[a]-yes], [[b]-no], [[1.5]-no], [["a"]-no], [[a|_]-yes]]).
law(often(Ks, kinds([_, 1, 1.5, "s", a, [], [_], 1r3], Ks), L), L, [[[variable, whole, other, other, name, other, term, other]]]).
law(( member(X-Y, [_-_, 1.5-1.5, 1.5-2.5, "s"-"s", "s"-"t", f(1.5)-f(1.5), f("s")-f("t")]), often(R, equal_parts(p(X, Y), R), L) ), L,
    [[same], [same], [other], [same], [other], [same], [other]]).
equal_parts(p(X, X), same) :- !.
equal_parts(_, other).
law(often(How, ( passed([1], f(Zs), Zs), ( cyclic_term(Zs) -> How = cyclic ; How = tree ) ), L), L, [[cyclic]]).
law(often(W-Z, ( freeze(V, W = woken(V)), joined([V], [1], [Z|_]), Z = 5 ), L), L, [[woken(5)-5]]).
law(( X = f(X), often(yes, ( joined([X], [], [Y]), Y == X ), L) ), L, [[yes]]).
nested(0, T, T) :- !.
nested(N, T, R) :- M is N-1, nested(M, (T, true), R).
law(( nested(20000, true, T), assertz((deep_body(N, M) :- T, M is N+1)), forall(between(1, 40, _), deep_body(1, _)), deep_body(5, R) ), R, [6]).

% Goals that wait for a result, and results that are there already
law(often(S, ( freeze(F, S = woken(F)), fib(7, F) ), L), L, [[woken(13)]]).
law(often(yes, ( dif(F, 13), fib(7, F) ), L), L, [[]]).
law(often(yes, ( freeze(Ys, ( Ys = [_|T], var(T) )), joined([1, 2], [3], Ys) ), L), L, [[yes]]).
law(often(T, ( X = f(T), joined([a], [b], T), X = f([a|_]) ), L), L, [[[a, b]]]).

% Clauses of a dynamic predicate come and go, in a transaction too.
:- dynamic([step/2, rate/1, level/2]).
step(N, M) :- N > 10, !, M = big.
step(N, M) :- M is N+1.
rate(3).
scaled(X, Y) :- rate(R), Y is X*R.
level(N, low) :- N < 5.
law(( often(M, step(1, M), A), often(M, step(11, M), B), asserta((step(1, M) :- !, M = one)), often(M, step(1, M), C),
     often(M, step(2, M), D) ), A-B-C-D, [[2]-[big]-[one]-[3]]).
law(( often(Y, scaled(2, Y), A), retract(rate(3)), assertz(rate(5)), often(Y, scaled(2, Y), B),
     \+ transaction(( retract(rate(5)), assertz(rate(7)), often(Y, scaled(2, Y), Now), nb_setval(inside, Now), fail )),
     nb_getval(inside, C), often(Y, scaled(2, Y), D),
     snapshot(( retract(rate(5)), often(Y, scaled(2, Y), Then), nb_setval(inside, Then) )),
     nb_getval(inside, E), often(Y, scaled(2, Y), F), retractall(rate(_)), often(Y, scaled(2, Y), G) ),
    [A, B, C, D, E, F, G], [[[6], [10], [14], [10], [], [10], []]]).
law(( often(L, level(3, L), A), assertz((level(N, high) :- N > 2)), often(L, level(3, L), B),
     often(L, level(7, L), C), retract((level(_, low) :- _)), often(L, level(3, L), D) ), A-B-C-D,
    [[low]-[low, high]-[high]-[high]]).
law(( forall(between(1, 300, I), ( retractall(rate(_)), assertz(rate(I)), scaled(2, Y), Y =:= 2*I )),
     often(Y, scaled(1, Y), L) ), L, [[300]]).
law(( retractall(rate(_)), forall(between(1, 40, I), assertz(rate(I))), findall(Y, ( scaled(1, Y), Y > 38 ), L),
     often(yes, scaled(1, 40), A) ), L-A, [[39, 40]-[yes]]).

% An edit can be public before its reader becomes current. Even with
% the same predicate revisions, open and released views can disagree.
:- dynamic lens_rate/1.
:- thread_local owner_rate/1.
lens_price(X,Y) :- lens_rate(N), Y is X*N.
owner_price(X,Y) :- owner_rate(N), Y is X*N.
other_change(G) :-
    setup_call_cleanup(engine_create(done,G,E),engine_next(E,done),engine_destroy(E)).
law(( retractall(lens_rate(_)),assertz(lens_rate(3)),
      transaction((other_change((retractall(lens_rate(_)),assertz(lens_rate(5)))),
                   often(Y,lens_price(2,Y),Before))),
      often(Y,lens_price(2,Y),After) ), Before-After, [[6]-[10]]).
law(( transaction((other_change(retractall(lens_rate(_))),often(Y,lens_price(2,Y),Inside)),
                  often(Y,lens_price(2,Y),Check),price_lock),
      often(Y,lens_price(2,Y),Final) ), Inside-Check-Final, [[10]-[]-[]]).
law(( engine_create(ok,(assertz(owner_rate(7)),engine_yield(ready),owner_price(2,14)),E),
      engine_next(E,ready),often(Y,owner_price(2,Y),Before),
      assertz(owner_rate(5)),often(Y,owner_price(2,Y),During),
      engine_next(E,ok),engine_destroy(E),often(Y,owner_price(2,Y),After) ),
    Before-During-After, [[]-[10]-[10]]).

% A clause that comes later, and other goals: a dynamic predicate, a call of a term, what is written
through(X, Y) :- changing(X, Z), Y = got(Z).
called(X, Y) :- G = fib(X, Y), call(G).
law(( retractall(changing(_, _)), assertz(changing(1, a)), often(Y, through(1, Y), A),
     assertz(changing(1, b)), often(Y, through(1, Y), B) ), A-B, [[got(a)]-[got(a), got(b)]]).
law(often(Y, called(7, Y), L), L, [[13]]).
writes(0) :- !.
writes(N) :- write(N), M is N-1, writes(M).
law(( forall(between(1, 100, _), with_output_to(string(_), writes(3))),
     with_output_to(string(S), writes(3)) ), S, ["321"]).

% Whether a call has left alternatives shows in the moment of a cleanup, and that stays as it is.
cut_after(N, X) :- fib(N, X), !.
cut_before(N, X) :- !, fib(N, X).
cut_between(N, X) :- fib(N, X), !, deep(N, _).
cut_twice(N, X) :- !, fib(N, X), !, fib(N, _).
cut_in_branch(N, Least) :- fib(N, X), ( X > Least -> ! ; true ).
cut_in_call(N, X) :- call(( fib(N, X), ! )).
in_condition(N, R) :- ( fib(N, 5) -> R = five ; R = other ).
in_negation(N) :- \+ fib(N, 4).
in_branch(N, X) :- ( N > 3 -> fib(N, X) ; deep(N, X) ).
through_both(N, X) :- deep(N, Y), fib(Y, X).
paired(_, b, one) :- true.
paired(X, X, two).
typed_apart(f(X), X) :- true.
typed_apart(g(X), X).
law(( member(G, [fib(5, _), fib(1, _), fib(0, _), once(fib(5, _)), ignore(fib(5, _)), \+ \+ fib(5, _), ( fib(5, _) -> true ; true ),
                 ( fib(5, _) *-> true ; true ), deep(5, _), sign(-3, _), sign(3, _), sorts(12, _), sorts(103, _),
                 joined([1], [2], _), turned([1, 2, 3], _), mirrored(leaf, _)]),
      often(O, order(G, O), [L]) ), G-L,
    [fib(5, _)-[answer, cleanup], fib(1, _)-[answer, cleanup], fib(0, _)-[answer, cleanup],
     once(fib(5, _))-[cleanup, answer], ignore(fib(5, _))-[cleanup, answer], ( \+ \+ fib(5, _) )-[cleanup, answer],
     ( fib(5, _) -> true ; true )-[cleanup, answer], ( fib(5, _) *-> true ; true )-[answer, cleanup],
     deep(5, _)-[cleanup, answer], sign(-3, _)-[cleanup, answer], sign(3, _)-[cleanup, answer], sorts(12, _)-[answer, cleanup],
     sorts(103, _)-[cleanup, answer], joined([1], [2], _)-[cleanup, answer], turned([1, 2, 3], _)-[cleanup, answer],
     mirrored(leaf, _)-[cleanup, answer]]).
law(( member(G, [cut_after(5, _), cut_before(5, _), cut_between(5, _), cut_twice(5, _), cut_in_branch(5, 3), cut_in_branch(5, 30),
                 cut_in_call(5, _), in_condition(5, _), in_negation(5), in_branch(5, _), in_branch(2, _), through_both(5, _),
                 paired(a, b, _), paired(a, a, _), typed_apart(f(1), _), typed_apart(g(1), _)]),
      often(O, order(G, O), [L]) ), G-L,
    [cut_after(5, _)-[cleanup, answer], cut_before(5, _)-[answer, cleanup], cut_between(5, _)-[cleanup, answer],
     cut_twice(5, _)-[answer, cleanup], cut_in_branch(5, 3)-[cleanup, answer], cut_in_branch(5, 30)-[answer, cleanup],
     cut_in_call(5, _)-[cleanup, answer], in_condition(5, _)-[cleanup, answer], in_negation(5)-[cleanup, answer],
     in_branch(5, _)-[answer, cleanup], in_branch(2, _)-[cleanup, answer], through_both(5, _)-[answer, cleanup],
     paired(a, b, _)-[answer, cleanup], paired(a, a, _)-[cleanup, answer], typed_apart(f(1), _)-[cleanup, answer],
     typed_apart(g(1), _)-[cleanup, answer]]).
% A goal that is entered again runs again, and calls after a goal has returned are not its own.
law(( member(G, [( member(_, [1, 2]), fib(1, _) ), ( member(_, [1, 2]), deep(1, _) ), ( fib(1, _), member(_, [1, 2]) ),
                 call_cleanup(( member(_, [1, 2]), fib(1, _) ), noted(inner)), ( call_cleanup(fib(1, _), noted(inner)), deep(1, _) )]),
      often(O, order(G, O), [L]) ), L,
    [[answer, answer, cleanup], [answer, cleanup, answer], [answer, answer, cleanup], [answer, answer, inner, cleanup],
     [answer, inner, cleanup]]).
:- det([exact/1, exact_deep/1]).
exact(X) :- fib(5, X).
exact_deep(X) :- deep(5, X).
rest_exact(N, X) :- deep(N, Y), $, fib(Y, X).
leaves(G, Left) :- catch(( G, Left = nothing ), error(determinism_error(_, det, Left, _), _), true).
law(( member(G, [exact(_), exact_deep(_), $(fib(5, _)), $(deep(5, _)), rest_exact(5, _), rest_exact(0, _)]),
      often(Left, leaves(G, Left), L) ), L, [[nondet], [nothing], [nondet], [nothing], [nondet], [nondet]]).

% The first goal of a clause that runs ties its name to what another module has. Later
% definitions, and texts that are loaded again, count from then on.
text(Name, Lines) :-
    atomic_list_concat(Lines, '\n', Text),
    setup_call_cleanup(open_string(Text, S), load_files(Name, [stream(S)]), close(S)).
has(M, Name, Has) :- ( current_predicate(M:N/2), N == Name -> Has = yes ; Has = no ).
uses(M) :-
    format(string(Module), ":- module(~q, []).", [M]),
    text(M, [Module, "uses(N, Y) :- ( N > 0 -> helps(N, Z) ; Z = none ), Y = u(Z).", "ties :- helps(1, _)."]).
helps(1, one).
law(( uses(low), often(Y, low:uses(0, Y), A), has(low, helps, Before), often(Y, low:uses(1, Y), B),
      has(low, helps, After) ), A-Before-B-After, [[u(none)]-no-[u(one)]-yes]).
law(( uses(high), often(Y, high:uses(0, Y), A), assertz(high:helps(1, own)), often(Y, high:uses(1, Y), B) ), A-B,
    [[u(none)]-[u(own)]]).
law(( uses(wide), wide:ties, often(Y, wide:uses(1, Y), A), abolish(wide:helps/2), assertz(wide:helps(1, own)),
      often(Y, wide:uses(1, Y), B) ), A-B, [[u(one)]-[u(own)]]).
law(( member(Part, [first, second]), format(string(Fact), "part(1, ~q).", [Part]),
      text(again, [":- module(again, []).", "value(X, Y) :- part(X, Z), Y = v(Z).", Fact]),
      often(Y, again:value(1, Y), L) ), L, [[v(first)], [v(second)]]).

% The first call of the second clause has an argument of which only a part is known, or one
% variable twice. A test there can hold that fails for an unbound variable.
partly(nonvar, one).
partly(nonvar, Z) :- is_bound(f(Z)), Z = two.
partly(differs, one).
partly(differs, Z) :- no_b(f(Z)), Z = two.
partly(deeper, one).
partly(deeper, Z) :- is_term(g(Z)), Z = two.
partly(equation, one).
partly(equation, Z) :- an_f(f(Z)), Z = two.
partly(within, one).
partly(within, Z) :- bound_within(f(g(Z))), Z = two.
partly(open, one).
partly(open, Z) :- is_bound(_), Z = two.
partly(output, one).
partly(output, Z) :- is_bound(Z), Z = two.
is_bound(X) :- nonvar(X).
no_b(X) :- X \= b.
is_term(X) :- is_compound(X).
is_compound(X) :- compound(X).
an_f(f(_)).
bound_within(f(Y)) :- nonvar(Y).
twice(nonvar, one).
twice(nonvar, Z) :- first_then_bound(W, W), Z = two.
twice(differs, one).
twice(differs, Z) :- first_then_no_2(W, W), Z = two.
twice(inside, one).
twice(inside, Z) :- first_then_inside(W, f(W)), Z = two.
twice(joined, one).
twice(joined, Z) :- W = V, first_then_bound(W, V), Z = two.
twice(apart, one).
twice(apart, Z) :- first_then_bound(_, _), Z = two.
twice(head, one).
twice(head, Z) :- same_then_bound(_, f(Z)), Z = two.
first_then_bound(A, B) :- A = 1, nonvar(B).
first_then_no_2(A, B) :- A = 1, B \= 2.
first_then_inside(A, f(B)) :- A = 1, nonvar(B).
same_then_bound(X, X) :- nonvar(X).
law(( member(K, [nonvar, differs, deeper, equation, within, open, output]), often(Z, partly(K, Z), L) ), K-L,
    [nonvar-[one, two], differs-[one, two], deeper-[one, two], equation-[one, two], within-[one, two], open-[one], output-[one]]).
law(( member(K, [nonvar, differs, inside, joined, apart, head]), often(Z, twice(K, Z), L) ), K-L,
    [nonvar-[one, two], differs-[one, two], inside-[one, two], joined-[one, two], apart-[one], head-[one, two]]).

% Numbers at the edges of a machine word, in a term that is given and in one that is not
at_limit(1, B) :- D is 4611686018427387903, B = [D].
at_limit(2, B) :- D is 4611686018427387904, B = [D].
at_limit(3, B) :- D is -4611686018427387904, B = [D].
at_limit(4, B) :- D is -4611686018427387905, B = [D].
at_limit(5, B) :- D is 9223372036854775807, B = [D].
at_limit(6, B) :- D is -9223372036854775808, B = [D].
at_limit(7, B) :- D is 9223372036854775808, B = [D].
at_limit(8, B) :- D is -9223372036854775809, B = [D].
in_pairs(K, B, R) :- ( K = 1, D is 4611686018427387904, B = f(D, D) -> R = pair ; R = other ).
law(( at_limit(K, [N]), often(yes, at_limit(K, [N]), Same), O is N+1, often(yes, at_limit(K, [O]), Other), often(yes, at_limit(K, [a]), Name),
      often(X, at_limit(K, X), New) ), K-N-Same-Other-Name-New,
    [1-4611686018427387903-[yes]-[]-[]-[[4611686018427387903]], 2-4611686018427387904-[yes]-[]-[]-[[4611686018427387904]],
     3-(-4611686018427387904)-[yes]-[]-[]-[[-4611686018427387904]], 4-(-4611686018427387905)-[yes]-[]-[]-[[-4611686018427387905]],
     5-9223372036854775807-[yes]-[]-[]-[[9223372036854775807]], 6-(-9223372036854775808)-[yes]-[]-[]-[[-9223372036854775808]],
     7-9223372036854775808-[yes]-[]-[]-[[9223372036854775808]], 8-(-9223372036854775809)-[yes]-[]-[]-[[-9223372036854775809]]]).
law(( member(B, [f(4611686018427387904, 4611686018427387904), f(4611686018427387904, 1), f(a, b), 4611686018427387904]),
      often(R, in_pairs(1, B, R), L) ), L, [[pair], [other], [other], [other]]).

% An output that occurs in an input, too. With the occurs check it can't get a value that holds it.
output_within(f(A), B) :- value_with(A, B), !.
value_with(A, g(A)).
value_with(_, two).
law(( set_prolog_flag(occurs_check, true), often(Z, output_within(f(Z), Z), L), set_prolog_flag(occurs_check, false) ), L, [[two]]).
law(often(yes, ( output_within(f(Z), Z), Z = g(Y), Y == Z ), L), L, [[yes]]).

% The same name in another module
law(( other_module:assertz(( fib(N, F) :- F = other(N) )), often(A, other_module:fib(12, A), L),
     often(B, fib(12, B), M) ), L-M, [[other(12)]-[144]]).

% Result construction can leave any one field to the last call.
chain(0, stop) :- !.
chain(N, node(N, T, tag(N))) :- M is N-1, chain(M, T).
check_chain(0, stop) :- !.
check_chain(N, node(N, T, tag(N))) :- M is N-1, check_chain(M, T).
law((chain(10000, T), check_chain(10000, T)), ok, [ok]).

emit_down(0, []) :- !.
emit_down(N, [N|T]) :- M is N-1, emit_down(M, T).
even_values([], []).
even_values([X|Xs], S) :-
    ( X mod 2 =:= 0 -> S = [X|Ys] ; S = Ys ), even_values(Xs, Ys).
law(( emit_down(12001, L), even_values(L, E), length(E, N), E = [A,B|_], last(E, Z),
      sum_list(E, Sum) ), [N,A,B,Z,Sum], [[6000,12000,11998,2,36006000]]).

% A prefix handed back to the search has the original tail's choices.
paths_down(0, [a]).
paths_down(0, [b]).
paths_down(N, [N|T]) :- N > 0, M is N-1, paths_down(M, T).
law((call_cleanup(paths_down(6000, L), Done = closed), last(L, X),
     (var(Done) -> Status = open ; Status = Done)), X-Status, [a-open,b-open]).
law((once(paths_down(6000, L)), last(L, X)), X, [a]).
law(( (emit_down(6000, L), fail ; true), var(L) ), ok, [ok]).
law(( freeze(L, (L = [_|T], var(T))), emit_down(6000, L), last(L, X) ), X, [1]).
break_down(0, _) :- throw(bottom).
break_down(N, [N|T]) :- N > 0, M is N-1, break_down(M, T).
law(( catch(break_down(6000, L), bottom, var(L)), var(L) ), ok, [ok]).

% A shared result field cannot be filled as if it occurred just once.
shared_tail(0, leaf) :- !.
shared_tail(N, fork(T,T)) :- M is N-1, shared_tail(M, T).
law(( shared_tail(12, fork(A,B)), same_term(A,B) ), ok, [ok]).

% A turn can extend either result, both or neither. An unchanged output
% and the open fields of the other must remain independent on retry.
parities([], [], []).
parities([X|Xs], A, B) :-
    ( X mod 2 =:= 0 -> A = [X|As], B = Bs ; A = As, B = [X|Bs] ),
    parities(Xs, As, Bs).
two_copies([], [], []).
two_copies([X|Xs], [X|As], [X|Bs]) :- two_copies(Xs, As, Bs).
both_fields(0, done, done) :- !.
both_fields(N, A, B) :- M is N-1, A = fork(N,As), B = fork(Bs,N), both_fields(M,As,Bs).
suffixes(0,[a],[1]).
suffixes(0,[b],[2]).
suffixes(N,[N|As],[N|Bs]) :- N > 0, M is N-1, suffixes(M,As,Bs).
fail_at_end(0,_,_) :- throw(bottom).
fail_at_end(N,[N|A],[N|B]) :- N > 0, M is N-1, fail_at_end(M,A,B).
law(often(A-B, parities([1,2,3,4],A,B), L), L, [[ [2,4]-[1,3] ]]).
law(( emit_down(15001,X), parities(X,A,B), length(A,NA), length(B,NB),
      A=[E|_], B=[O|_], last(A,EA), last(B,OB), sum_list(A,SA), sum_list(B,SB) ),
    [NA,NB,E,O,EA,OB,SA,SB], [[7500,7501,15000,15001,2,1,56257500,56265001]]).
law(( emit_down(9000,X), even_values(X,Y), parities(Y,A,B), A == Y ), B, [[]]).
law(( emit_down(9000,X), two_copies(X,A,B), A == X, B == X ), ok, [ok]).
law(often(A-B, both_fields(2,A,B), L), L,
    [[fork(2,fork(1,done))-fork(fork(done,1),2)]]).
law(( suffixes(6000,A,B), last(A,X), last(B,Y) ), X-Y, [a-1,b-2]).
law(( catch(fail_at_end(6000,A,B),bottom,(var(A),var(B))),var(A),var(B) ), ok, [ok]).
law(( (two_copies([a,b],A,B),fail;true), var(A),var(B) ), ok, [ok]).
law(often(ok, parities([1,2],A,A), L), L, [[]]).
law(( two_copies([X],A,X), A=[X], cyclic_term(X) ), ok, [ok]).
law(( set_prolog_flag(occurs_check,true), often(ok,two_copies([X],_,X),L),
      set_prolog_flag(occurs_check,false) ), L, [[]]).
law(( freeze(B,(B=[_|Xs],var(Xs))), two_copies([a,b],A,B) ), A-B, [[a,b]-[a,b]]).

% Recursive guards with a pending addition in every caller, a tail
% recurrence, and two local results consumed by one expression.
triangular(N, S) :- N =:= 0, S = 0.
triangular(N, S) :- N > 0, M is N-1, triangular(M, T), S is T+N.
incremental_sum(N, A, S) :- N =:= 0, S = A.
incremental_sum(N, A, S) :- N > 0, M is N-1, B is A+N, incremental_sum(M, B, S).
branches(N, X) :- N < 2, X = 1.
branches(N, X) :- N >= 2, I is N-1, J is N-2, branches(I,U), branches(J,V), X is U+V.
law(triangular(4096, X), X, [8390656]).
law(incremental_sum(4096, 3, X), X, [8390659]).
law(branches(16, X), X, [1597]).
law(incremental_sum(1024, 4611686018427387904, 0), ok, []).
law(( incremental_sum(1200, 9223372036854775807, N), N > 9223372036854775807,
      N =:= 9223372036854775807+720600 ), ok, [ok]).
law(( triangular(800, X), fail ; var(X), triangular(12, X) ), X, [78]).
law(( freeze(X, Y = X), triangular(555, X) ), Y, [154290]).
law(( call_cleanup(triangular(400, S), Done = yes), (var(Done) -> K = later ; K = Done) ),
    S-K, [80200-later]).

:- initialization(( check_laws(often_called), halt )).
