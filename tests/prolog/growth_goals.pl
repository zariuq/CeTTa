% Growth of CPU time with the depth of a goal. A call, and a clause for its
% body, looks at the goals inside control constructs and behind qualifiers
% before any of them runs, and at each once. As in growth.pl, 32 times the
% depth must take less than 32^1.5 times the time, halfway between linear and
% quadratic. The faster of two runs counts at the smaller depth, and a run
% that fails or raises an error fails the test. Other work on the machine can
% slow a run down, so only what is too slow three times counts.
:- dynamic(deep/0).

around(mixed, G, (true, u:(\+ v:(\+ G)))).
around(negated, G, (true, \+ \+ G)).
around(right, G, (true, user:G)).
around(left, G, (user:G, true)).
% The parts are shared: written out, the goal would be of exponential size.
around(shared, G, u:(G ; G)).

goal(0, _, true) :- !.
goal(N, Kind, G) :- around(Kind, G1, G), N1 is N-1, goal(N1, Kind, G1).

work(called, Kind, N) :- goal(N, Kind, G), call(G), !.
work(stored, Kind, N) :-
    goal(N, Kind, G), assertz((deep :- G)), deep, !, retract((deep :- _)).

seconds(W, Kind, N, S) :-
    statistics(cputime, A), \+ \+ work(W, Kind, N), statistics(cputime, B), S is B - A.
growth(W, Kind, R) :-
    seconds(W, Kind, 10000, A), seconds(W, Kind, 10000, B), seconds(W, Kind, 320000, C),
    R is C / max(min(A, B), 0.001).
measured(W, Kind, R) :- catch(growth(W, Kind, R), R, true), !.
measured(_, _, failed).
bounded(R) :- number(R), R < 32 ** 1.5.
wrong(W-Kind-R) :-
    around(Kind, _, _), clause(work(W, _, _), _),
    \+ ( between(1, 2, _), measured(W, Kind, Q), bounded(Q) ),
    measured(W, Kind, R), \+ bounded(R).

:- initialization((
    findall(W, wrong(W), Ws),
    ( Ws == [] -> write('PASS: calls and clauses take time linear in the depth of their goals'), nl
    ; write('FAIL: '), write(Ws), nl, halt(1) ), halt )).
