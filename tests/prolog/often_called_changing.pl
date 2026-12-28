% Calls that were made often before, in a program that gives arguments of terms other values. A part of
% an argument that is in a result is the same term, so both change, and an alternative of a call sees
% what has been changed for good since.
:- use_module(laws).
:- use_module(often).
:- discontiguous law/3.

passed([], Ys, Ys).
passed([X|Xs], Ys, [X|Zs]) :- passed(Xs, Ys, Zs).
wrapped(X, w(X, new(X))).
law(( often(yes, wrapped(counter(0), _), _), C = counter(0), wrapped(C, W), passed([1], C, [_|D]), setarg(1, C, 5) ), W-D,
    [w(counter(5), new(counter(5)))-counter(5)]).
law(( often(yes, wrapped(1, _), _), wrapped(1, W), arg(2, W, New), setarg(1, New, 7) ), W, [w(1, new(7))]).

in_box(B, one) :- B \= box(2).
in_box(B, two) :- B \= box(1).
law(often(X, ( T =.. [box, 1], in_box(T, X), nb_setarg(1, T, 2) ), L), L, [[one, two]]).
law(often(X, ( T =.. [box, 1], in_box(T, X), setarg(1, T, 2) ), L), L, [[one]]).

% Counting with a term that is changed, for good and only until the search goes back
counted(N, K) :- C = count(0), ( between(1, N, _), arg(1, C, K0), K1 is K0+1, nb_setarg(1, C, K1), fail ; arg(1, C, K) ).
moved(P, Dx, Dy) :- P = at(X0, Y0), X is X0+Dx, Y is Y0+Dy, setarg(1, P, X), setarg(2, P, Y).
steps(0, _) :- !.
steps(N, P) :- moved(P, 1, 2), M is N-1, steps(M, P).
law(( member(N, [0, 5]), often(K, counted(N, K), L) ), L, [[0], [5]]).
law(often(P, ( X = 0, P =.. [at, X, X], steps(10, P) ), L), L, [[at(10, 20)]]).
law(often(P, ( P = at(0, 0), ( steps(3, P), fail ; steps(2, P) ) ), L), L, [[at(2, 4)]]).
law(( P = at(1, 1), Q = held(P, P), often(yes, passed([Q], [], _), _), passed([Q], [], [held(A, B)]), setarg(1, P, 9) ), A-B, [at(9, 1)-at(9, 1)]).

:- initialization(( check_laws(often_called_changing), halt )).
