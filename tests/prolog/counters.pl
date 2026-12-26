% A program that assigns the argument of counters, and of nothing else. What it does with other terms
% goes as in any program, and whatever holds a counter sees it change.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

tick(C) :- C = count(N), M is N+1, nb_setarg(1, C, M).
put(C, V) :- C = count(_), setarg(1, C, V).
law(( C = count(0), tick(C), tick(C) ), C, [count(2)]).
law(( C = count(0), ( put(C, 5), fail ; true ) ), C, [count(0)]).
law(( C = count(0), member(X, [a, b]), tick(C) ), X-C, [a-count(1), b-count(2)]).

% Walks that copy their input, and what they are used for
joined([], Ys, Ys).
joined([X|Xs], Ys, [X|Zs]) :- joined(Xs, Ys, Zs).
turned([], []).
turned([X|Xs], Ys) :- turned(Xs, Zs), joined(Zs, [X], Ys).
grown(z, z).
grown(s(N), s(M)) :- grown(N, M).
law(( joined([1, 2], [3], L), turned(L, R), grown(s(s(z)), N) ), L-R-N, [[1, 2, 3]-[3, 2, 1]-s(s(z))]).
law(( joined([1, 2], X, L), X = [f(Y)], Y = 3 ), L, [[1, 2, f(3)]]).
law(( joined([1, 2], [X], L), X = 3 ), L, [[1, 2, 3]]).
law(( joined([X, 2], [3], L), X = 1 ), L, [[1, 2, 3]]).
law(( L = [_, _|T], joined([1, 2], [3], L) ), T, [[3]]).
law(( joined([1, 2], [3], [1, 3|_]) ), x, []).
law(( joined([1, 2], [3], L), member(X, L) ), X, [1, 2, 3]).
law(findall(L, ( member(X, [1, 2]), joined([X], [0], L) ), Ls), Ls, [[[1, 0], [2, 0]]]).
law(( T = t(L, L), joined([a], [b], L) ), T, [t([a, b], [a, b])]).
law(( findall(X, between(1, 400, X), L), turned(L, R), R = [X|_], length(R, N) ), X-N, [400-400]).

% The elements are the same terms on both sides, also when one is assigned later.
law(( C = count(0), joined([C, a], [b], L), tick(C) ), L, [[count(1), a, b]]).
law(( joined([count(0)], [b], [C|_]), tick(C), tick(C) ), C, [count(2)]).
law(( C = count(0), joined([a], [C], L), tick(C), L = [_, D], put(D, 9) ), C-L, [count(9)-[a, count(9)]]).
law(( C = count(0), joined([f(C)], [], [F]), tick(C) ), F, [f(count(1))]).
law(( C = count(0), joined([C], [], L), ( put(C, 7), fail ; true ) ), L, [[count(0)]]).
law(( C = count(X), joined([X, 1], [], L), put(C, 7) ), L, [[7, 1]]).
law(( C = count(X), joined([a, b], [], X), tick_list(C) ), C, [count([x, a, b])]).
tick_list(C) :- C = count(L), nb_setarg(1, C, [x|L]).

% A goal that waits for the output sees it grow.
law(( freeze(L, ( L = [_|T], ( var(T) -> R = early ; R = late ) )), joined([1, 2], [3], L) ), R, [early]).
law(( C = count(0), freeze(L, tick(C)), joined([1, 2], [3], L) ), C-L, [count(1)-[1, 2, 3]]).

% Facts and clauses are chosen as in any program. For a counter, what it holds at the call decides which
% of them can still come, whatever happens to it before they do.
color(1, red). color(2, green). color(3, blue).
kind(f(1, a), one). kind(f(2, _), two). kind(f(_, b), b).
law(color(2, X), X, [green]).
law(color(X, Y), X-Y, [1-red, 2-green, 3-blue]).
law(( color(X, Y), Y \== red ), X, [2, 3]).
law(( kind(f(2, b), X) ), X, [two, b]).
law(( kind(f(X, a), Y) ), X-Y, [1-one, 2-two]).
state(count(0), zero). state(count(1), one). state(count(_), many).
law(( C = count(0), findall(S, state(C, S), A), tick(C), findall(S, state(C, S), B) ), A-B,
    [[zero, many]-[one, many]]).
law(( C = count(0), findall(S, ( state(C, S), tick(C) ), L) ), L-C, [[zero, many]-count(2)]).
law(( C = count(0), state(C, S), put(C, 5) ), S-C, [zero-count(5), many-count(5)]).

:- initialization(( check_laws(counters), halt )).
