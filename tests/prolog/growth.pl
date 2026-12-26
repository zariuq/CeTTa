% Growth of CPU time with the size of the input. Increasing the list,
% alias chain or range of nested keys 32 times must multiply its time by less
% than 32^1.5, a growth exponent of 1.5, halfway between linear and
% quadratic. Report naive reverse alongside it as a comparison.
% Faster implementations are welcome. Each run checks its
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
work(parts, N) :- read_parts(N).
work(spines, N) :- read_spines(N).

% A key inside a partially open head. The variable is shared with the
% output. Front insertion puts the smaller keys first, so a linear
% scan up to each requested key would take quadratic time in N.
:- dynamic(stored/2).
install_parts(0) :- !.
install_parts(I) :-
    asserta(stored(node(X,tag(I)),X)), J is I-1, install_parts(J).
read_parts(0) :- !.
read_parts(I) :-
    stored(node(7,tag(I)),V), V == 7, !, J is I-1, read_parts(J).

% Equal-length ground terms that differ only at the end. Doubling the
% number of terms leaves the cost of constructing each question fixed.
:- dynamic(numbered/2).
wrap(0, V, V) :- !.
wrap(N, V, [s,T]) :- M is N-1, wrap(M, V, T).
install_spines(0) :- !.
install_spines(I) :-
    wrap(96, I, T), asserta(numbered(T,I)), J is I-1, install_spines(J).
read_spines(0) :- !.
read_spines(I) :-
    wrap(96, I, T), numbered(T,V), V == I, !, J is I-1, read_spines(J).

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
    ratio(parts, 128, Parts),
    ratio(spines, 32, Spines),
    ratio(page, 128, Page),
    ratio(nrev, 100, Quadratic),
    write(growth(len(Linear), aliases(Aliases), parts(Parts), spines(Spines),
                 page(Page), bound(Bound), nrev(Quadratic))), nl,
    Linear < Bound, Aliases < Bound, Parts < Bound, Spines < Bound, Page < Bound.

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
:- install_parts(4096), retract(clock(_)), statistics(cputime,T), assertz(clock(T)).
:- work(parts, 128), assertz(done(parts, 128)).   :- lap(parts, 128).
:- work(parts, 4096), assertz(done(parts, 4096)). :- lap(parts, 4096).
:- work(parts, 128), assertz(done(parts, 128)).   :- lap(parts, 128).
:- work(parts, 4096), assertz(done(parts, 4096)). :- lap(parts, 4096).
:- work(parts, 128), assertz(done(parts, 128)).   :- lap(parts, 128).
:- work(parts, 4096), assertz(done(parts, 4096)). :- lap(parts, 4096).
:- work(parts, 128), assertz(done(parts, 128)).   :- lap(parts, 128).
:- work(parts, 4096), assertz(done(parts, 4096)). :- lap(parts, 4096).
:- work(parts, 128), assertz(done(parts, 128)).   :- lap(parts, 128).
:- work(parts, 4096), assertz(done(parts, 4096)). :- lap(parts, 4096).
:- install_spines(1024), retract(clock(_)), statistics(cputime,T), assertz(clock(T)).
:- work(spines, 32), assertz(done(spines, 32)).     :- lap(spines, 32).
:- work(spines, 1024), assertz(done(spines, 1024)). :- lap(spines, 1024).
:- work(spines, 32), assertz(done(spines, 32)).     :- lap(spines, 32).
:- work(spines, 1024), assertz(done(spines, 1024)). :- lap(spines, 1024).
:- work(spines, 32), assertz(done(spines, 32)).     :- lap(spines, 32).
:- work(spines, 1024), assertz(done(spines, 1024)). :- lap(spines, 1024).
:- work(spines, 32), assertz(done(spines, 32)).     :- lap(spines, 32).
:- work(spines, 1024), assertz(done(spines, 1024)). :- lap(spines, 1024).
:- work(spines, 32), assertz(done(spines, 32)).     :- lap(spines, 32).
:- work(spines, 1024), assertz(done(spines, 1024)). :- lap(spines, 1024).
% Tabled self-read with a long common prefix. Observe a fixed-size
% page of answers and check every observed suffix is a proper list.
:- use_module(library(solution_sequences),[call_nth/2]).
:- table residual/2.
residual([start|S],S).
residual(Input,T) :- residual(Input,S), S=[a|T].
letters(0,[]) :- !.
letters(N,[a|L]) :- K is N-1, letters(K,L).
work_page(N) :-
    abolish_all_tables, letters(N,L), call_nth((residual([start|L],R),is_list(R)),10).
:- retract(clock(_)), statistics(cputime,T), assertz(clock(T)).
:- work_page(128), assertz(done(page,128)).   :- lap(page,128).
:- work_page(4096), assertz(done(page,4096)). :- lap(page,4096).
:- work_page(128), assertz(done(page,128)).   :- lap(page,128).
:- work_page(4096), assertz(done(page,4096)). :- lap(page,4096).
:- work_page(128), assertz(done(page,128)).   :- lap(page,128).
:- work_page(4096), assertz(done(page,4096)). :- lap(page,4096).
:- work_page(128), assertz(done(page,128)).   :- lap(page,128).
:- work_page(4096), assertz(done(page,4096)). :- lap(page,4096).
:- work_page(128), assertz(done(page,128)).   :- lap(page,128).
:- work_page(4096), assertz(done(page,4096)). :- lap(page,4096).
:- check -> write('PASS: recursion, aliases, tabled reads and nested lookups meet the growth bound'), nl ; halt(1).
