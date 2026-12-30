:- use_module(laws).
:- use_module(library(clp/simplex)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Linear programs, with rational numbers and hence exact answers. */

post([]) --> [].
post([N-C|Cs]) --> !, constraint(N, C), post(Cs).
post([C|Cs]) --> constraint(C), post(Cs).
solved(Direction, Cs, Objective, S) :- gen_state(S0), post(Cs, S0, S1), call(Direction, Objective, S1, S).
found(Direction, Cs, Objective, Xs, V-Vs) :- solved(Direction, Cs, Objective, S), objective(S, V), maplist(variable_value(S), Xs, Vs).
answer(G, X, R) :- ( G -> R = X ; R = no ).
error_of(G, R) :- catch(( G -> R = yes ; R = no ), error(E, _), R = E).

/* The examples of the manual. */
law(found(minimize, [[0.3*x1, 0.1*x2] =< 2.7, [0.5*x1, 0.5*x2] = 6, [0.6*x1, 0.4*x2] >= 6, [x1] >= 0, [x2] >= 0], [0.4*x1, 0.5*x2], [x1, x2], R), R, [21r4-[15r2, 9r2]]).
law(found(maximize, [[6*x(1), 4*x(2)] =< 8, [x(1)] =< 1, [x(2)] =< 2], [7*x(1), 4*x(2)], [x(1), x(2)], R), R, [9-[1, 1r2]]).
law(found(maximize, [[6*x(1), 4*x(2)] =< 8, [x(1)] =< 1, [x(2)] =< 2, integral(x(1)), integral(x(2))], [7*x(1), 4*x(2)], [x(1), x(2)], R), R, [8-[0, 2]]).
law(found(minimize, [[c(1), 5*c(5), 20*c(20)] = 111, [c(1)] =< 3, [c(5)] =< 20, [c(20)] =< 10, [c(1)] >= 0, [c(5)] >= 0, [c(20)] >= 0,
                     integral(c(1)), integral(c(5)), integral(c(20))], [c(1), c(5), c(20)], [c(1), c(5), c(20)], R), R, [8-[1, 2, 5]]).

/* Bounds of any kind, no solution, no bound, nothing at all. */
law(( member(D-Cs-O, [maximize-[[x] =< 3]-[x], maximize-[[x] >= 3]-[x], maximize-[[x] =< 3, [x] >= 5]-[x], minimize-[]-[x], minimize-[[x] >= 3]-[2*x], maximize-[]-[], maximize-[[x, y] = 4, [x, -1*y] = 2]-[x],
     maximize-[[x] =< 2.5]-[x], maximize-[[x] =< 5 rdiv 2]-[4*x], maximize-[[x] =< -3]-[x], maximize-[[2*x] =< 7, integral(x)]-[x], maximize-[[2*x] = 5, integral(x)]-[x], minimize-[[2*x] >= 7, integral(x)]-[x]]),
     answer(found(D, Cs, O, [x, z], F), F, R) ), R,
    [3-[3, 0], no, no, 0-[0, 0], 6-[3, 0], 0-[0, 0], 3-[3, 0], 5r2-[5r2, 0], 10-[5r2, 0], no, 3-[3, 0], no, 4-[4, 0]]).

/* What one more unit of each constraint is worth. */
law(( solved(maximize, [a-([x] =< 4), b-([2*y] =< 12), f(c)-([3*x, 2*y] =< 18)], [3*x, 5*y], S), objective(S, V), maplist(shadow_price(S), [a, b, f(c)], Ps), answer(shadow_price(S, d, _), yes, R) ), V-Ps-R,
    [36-[0, 3r2, 1]-no]).
law(( solved(minimize, [a-([x] >= 4), b-([y] >= 2), c-([x, y] >= 10)], [2*x, 3*y], S), objective(S, V), maplist(shadow_price(S), [a, b, c], Ps) ), V-Ps, [22-[0, 1, 2]]).
law(( gen_state(S0), constraint(a, [x] =< 4, S0, S1), constraint_add(a, [2*y], S1, S2), constraint([y] =< 1, S2, S3), maximize([x, 3*y], S3, S), objective(S, V), maplist(variable_value(S), [x, y], Vs),
      answer(constraint_add(b, [y], S2, _), yes, R) ), V-Vs-R, [5-[2, 1]-no]).

/* Random programs. That a plan is best is proved by the prices: all limits at these prices are worth as much
 * as the plan, and no variable is worth more (or, when minimizing, less) than what it uses at these prices. */
random_numbers(N, M, S0, S, Ns) :- ( N =:= 0 -> Ns = [], S = S0 ; S1 is (S0*1103515245+12345) mod 2147483648, R is 1+(S1 // 65536) mod M, Ns = [R|Rest], N1 is N-1, random_numbers(N1, M, S1, S, Rest) ).
random_program(Seed, Rows, Limits, Worths) :-
    random_numbers(8, 6, Seed, S1, [A, B, C, D, E, F, G, H]), random_numbers(4, 20, S1, S2, Limits), random_numbers(2, 7, S2, _, Worths), Rows = [[A, B], [C, D], [E, F], [G, H]].
products([], [], []).
products([A|As], [X|Xs], [A*X|Ts]) :- products(As, Xs, Ts).
inner([], [], 0).
inner([A|As], [B|Bs], S) :- inner(As, Bs, S0), S is S0+A*B.
limited(maximize, Terms, B, Terms =< B).
limited(minimize, Terms, B, Terms >= B).
at_most(maximize, X, Y) :- X =< Y.
at_most(minimize, X, Y) :- X >= Y.
proved(Direction, Seed) :-
    random_program(Seed, Rows, Limits, Worths), Xs = [x, y], Names = [a, b, c, d], products(Worths, Xs, Objective),
    maplist([Name, Row, B, Name-C]>>( products(Row, Xs, Terms), limited(Direction, Terms, B, C) ), Names, Rows, Limits, Cs),
    solved(Direction, Cs, Objective, S), objective(S, V), maplist(variable_value(S), Xs, Vs), maplist(shadow_price(S), Names, Ps),
    \+ ( ( member(N, Vs) ; member(N, Ps) ), N < 0 ), inner(Worths, Vs, V), inner(Limits, Ps, V),
    \+ ( nth1(I, Rows, Row), nth1(I, Limits, B), inner(Row, Vs, Used), \+ at_most(Direction, Used, B) ),
    \+ ( nth1(J, Worths, W), findall(A, ( member(Row, Rows), nth1(J, Row, A) ), Column), inner(Column, Ps, Q), \+ at_most(Direction, W, Q) ).
law(( member(Direction, [maximize, minimize]), between(1, 150, Seed), \+ proved(Direction, Seed) ), Direction-Seed, []).

/* Whole numbers: a knapsack against all possible loads. */
knapsack(Seed, V-Best) :-
    random_numbers(5, 7, Seed, S1, Ws), random_numbers(5, 9, S1, _, Vs), Xs = [a, b, c, d, e],
    products(Ws, Xs, Load), products(Vs, Xs, Goal), findall([X] =< 1, member(X, Xs), Ones), findall(integral(X), member(X, Xs), Is), append([[Load =< 13], Ones, Is], Cs),
    found(maximize, Cs, Goal, [], V-_), findall(T, ( length(Bs, 5), each_bit(Bs), inner(Ws, Bs, L), L =< 13, inner(Vs, Bs, T) ), Ts), max_list(Ts, Best).
each_bit([]).
each_bit([B|Bs]) :- member(B, [0, 1]), each_bit(Bs).
law(( between(1, 12, Seed), knapsack(Seed, V-Best), V =\= Best ), Seed-V-Best, []).

/* Transportation and assignment. */
law(transportation([12, 7, 14], [3, 15, 9, 6], [[20, 50, 10, 60], [70, 40, 60, 30], [40, 80, 70, 40]], T), T, [[[0, 3, 9, 0], [0, 7, 0, 0], [3, 5, 0, 6]]]).
law(( member(S-D-C, [[5, 5]-[5, 5]-[[1, 2], [3, 1]], [5, 5]-[4, 6]-[[1, 2], [3, 1]], [0, 5]-[4, 1]-[[1, 2], [3, 1]], [1, 2]-[1]-[[5], [6]], [2]-[1, 1]-[[1]], [1]-[1]-[[5]]]), answer(transportation(S, D, C, T), T, R) ), R,
    [[[5, 0], [0, 5]], [[4, 1], [0, 5]], [[0, 0], [4, 1]], no, no, [[1]]]).
law(( member(C, [[[1, 2], [2, 1]], [[4, 1, 3], [2, 0, 5], [3, 2, 2]], [[5]], [[1, 1], [1, 1]], [[1, 2, 3], [1, 2, 3], [1, 2, 3]], [[1], [2]]]), answer(assignment(C, A), A, R) ), R,
    [[[1, 0], [0, 1]], [[0, 1, 0], [1, 0, 0], [0, 0, 1]], [[1]], [[1, 0], [0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], no]).
cheapest(Seed, V-Best) :-
    random_numbers(16, 10, Seed, _, Ns), rows_of(Ns, Costs), assignment(Costs, A), append(Costs, Cs), append(A, As), inner(Cs, As, V),
    findall(T, ( permutation([1, 2, 3, 4], P), maplist([Row, J, C]>>nth1(J, Row, C), Costs, P, Ps), sum_list(Ps, T) ), Ts), min_list(Ts, Best).
rows_of([], []).
rows_of([A, B, C, D|Ns], [[A, B, C, D]|Rows]) :- rows_of(Ns, Rows).
law(( between(1, 40, Seed), cheapest(Seed, V-Best), V =\= Best ), Seed-V-Best, []).

/* What cannot be read, and a state at the wrong time. */
law(( gen_state(S0), member(C, [[x] =< a, [a*b] =< 3, [x*2] =< 3, [_] =< 3, [x] =< _, _ =< 3, [x] < 3, foo]), error_of(( constraint(C, S0, S1), maximize([x], S1, _) ), R) ), R,
    [type_error(evaluable, a/0), type_error(evaluable, a/0), type_error(evaluable, x/0), instantiation_error, instantiation_error, instantiation_error, no, no]).
law(( solved(maximize, [[x] =< 4], [x], S), gen_state(S0), member(G, [constraint([x] =< 2, S, _), maximize([x], S, _), objective(S0, _), variable_value(S0, x, _), constraint([x] =< 3, _, _),
     transportation([a], [1], [[5]], _), transportation(_, [1], [[5]], _), transportation([1], [1], [[a]], _), assignment([[a]], _), assignment(_, _), gen_state_clpr(foo, _)]), error_of(G, R) ), R,
    [no, no, no, no, instantiation_error, type_error(evaluable, a/0), instantiation_error, type_error(evaluable, a/0), type_error(evaluable, a/0), instantiation_error, type_error(list, foo)]).

:- initialization(( check_laws(linear_programs), halt )).
