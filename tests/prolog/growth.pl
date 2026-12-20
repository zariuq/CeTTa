% Growth of CPU time with the size of the input. Making either the list
% or the chain of aliases 32 times longer must multiply its time by less
% than 32^1.5, a growth exponent of 1.5, halfway between linear and
% quadratic. Report naive reverse alongside it as a comparison.
% Faster implementations of either are welcome. Each run checks its
% answer and records its success, and the clock is read in the directive
% after it. The fastest of five runs counts; a run that fails, or leaves no
% record, fails the test.

len([], 0).
len([_|T], N) :- len(T, M), N is M + 1.

nrev([], []).
nrev([H|T], R) :- nrev(T, RT), app(RT, [H], R).

app([], L, L).
app([H|T], L, [H|R]) :- app(T, L, R).

list(0, []) :- !.
list(N, [N|T]) :- M is N - 1, list(M, T).

% Extend one class, read it through its oldest and newest names, and
% retry after joining a different pair. Each retry restores two classes.
aliases(0,A,B) :- !, A == B.
aliases(N,A,B) :-
    var(C), var(D), D=B, compare(<,A,C),
    ( C=D, A==C, fail ; C @> D ),
    M is N-1, aliases(M,A,D).

work(len, N) :- list(N, L), len(L, N).
work(nrev, N) :- list(N, L), nrev(L, R), ascending(R, 1, N).
work(aliases, N) :- aliases(N,A,A).

ascending([], I, N) :- I =:= N + 1.
ascending([I|R], I, N) :- J is I + 1, ascending(R, J, N).

:- dynamic(clock/1).
:- dynamic(fastest/3).
:- dynamic(done/2).
:- dynamic(failed/2).

lap(Work, N) :-
    statistics(cputime, T), retract(clock(T0)), assertz(clock(T)),
    S is T - T0,
    (   retract(done(Work, N))
    ->  (   fastest(Work, N, F), F =< S
        ->  true
        ;   retractall(fastest(Work, N, _)), assertz(fastest(Work, N, S))
        )
    ;   assertz(failed(Work, N))
    ).

ratio(Work, N, R) :-
    fastest(Work, N, A), M is 32 * N, fastest(Work, M, B), R is B / A.

check :-
    \+ failed(_, _),
    Bound is 32 ** 1.5,
    ratio(len, 1000, Linear),
    ratio(aliases, 1000, Aliases),
    ratio(nrev, 100, Quadratic),
    write(growth(len(Linear), aliases(Aliases), bound(Bound), nrev(Quadratic))), nl,
    Linear < Bound, Aliases < Bound.

:- statistics(cputime, T), assertz(clock(T)).
:- work(len, 1000), assertz(done(len, 1000)).  :- lap(len, 1000).
:- work(len, 32000), assertz(done(len, 32000)).  :- lap(len, 32000).
:- work(nrev, 100), assertz(done(nrev, 100)).  :- lap(nrev, 100).
:- work(nrev, 3200), assertz(done(nrev, 3200)).  :- lap(nrev, 3200).
:- work(len, 1000), assertz(done(len, 1000)).  :- lap(len, 1000).
:- work(len, 32000), assertz(done(len, 32000)).  :- lap(len, 32000).
:- work(nrev, 100), assertz(done(nrev, 100)).  :- lap(nrev, 100).
:- work(nrev, 3200), assertz(done(nrev, 3200)).  :- lap(nrev, 3200).
:- work(len, 1000), assertz(done(len, 1000)).  :- lap(len, 1000).
:- work(len, 32000), assertz(done(len, 32000)).  :- lap(len, 32000).
:- work(nrev, 100), assertz(done(nrev, 100)).  :- lap(nrev, 100).
:- work(nrev, 3200), assertz(done(nrev, 3200)).  :- lap(nrev, 3200).
:- work(len, 1000), assertz(done(len, 1000)).  :- lap(len, 1000).
:- work(len, 32000), assertz(done(len, 32000)).  :- lap(len, 32000).
:- work(nrev, 100), assertz(done(nrev, 100)).  :- lap(nrev, 100).
:- work(nrev, 3200), assertz(done(nrev, 3200)).  :- lap(nrev, 3200).
:- work(len, 1000), assertz(done(len, 1000)).  :- lap(len, 1000).
:- work(len, 32000), assertz(done(len, 32000)).  :- lap(len, 32000).
:- work(nrev, 100), assertz(done(nrev, 100)).  :- lap(nrev, 100).
:- work(nrev, 3200), assertz(done(nrev, 3200)).  :- lap(nrev, 3200).
:- work(aliases, 1000), assertz(done(aliases, 1000)).  :- lap(aliases, 1000).
:- work(aliases, 32000), assertz(done(aliases, 32000)). :- lap(aliases, 32000).
:- work(aliases, 1000), assertz(done(aliases, 1000)).  :- lap(aliases, 1000).
:- work(aliases, 32000), assertz(done(aliases, 32000)). :- lap(aliases, 32000).
:- work(aliases, 1000), assertz(done(aliases, 1000)).  :- lap(aliases, 1000).
:- work(aliases, 32000), assertz(done(aliases, 32000)). :- lap(aliases, 32000).
:- work(aliases, 1000), assertz(done(aliases, 1000)).  :- lap(aliases, 1000).
:- work(aliases, 32000), assertz(done(aliases, 32000)). :- lap(aliases, 32000).
:- work(aliases, 1000), assertz(done(aliases, 1000)).  :- lap(aliases, 1000).
:- work(aliases, 32000), assertz(done(aliases, 32000)). :- lap(aliases, 32000).
:- check -> write('PASS: linear recursion stays linear'), nl ; halt(1).
