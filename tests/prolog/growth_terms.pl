% Growth of CPU time with the size of the terms that bindings mention, and of
% the texts that are read by position. As in
% growth.pl, 32 times the size must take less than 32^1.5 times the time,
% halfway between linear and quadratic. The fastest of two runs counts.

none(_).
same(X, X).
build(0, []) :- !.
build(N, [a|T]) :- N1 is N-1, build(N1, T).
open(0, _) :- !.
open(N, [_|T]) :- N1 is N-1, open(N1, T).
loop(0, _, _) :- !.
loop(N, L, R) :- R = f(L, R1), N1 is N-1, loop(N1, L, R1).

% a list of different free variables, a closed list and an open one below a
% growing term
work(vars, N) :- length(L, N), loop(N, L, _).
work(closed, N) :- build(N, L), loop(N, L, _).
work(open, N) :- open(N, L), loop(N, L, _).
% two free variables below nested constructors, through an output
work(nest, N) :- nest(N, p(_, _)).
nest(0, _) :- !.
nest(N, T) :- wrap(T, T1), N1 is N-1, nest(N1, T1).
wrap(T, f(T)).
% a goal waits at every level, below a term that nobody reads any more
work(levels, N) :- levels(N, N).
levels(0, 0) :- !.
levels(N, S) :- M is N-1, first(t(M, N, N), X), levels(M, S1), S is S1 + N - X.
first(t(X, _, _), X).
% walks by the first of two parts that are the same
work(twins, N) :- M is N // 8, twins(M, T), depth(T, M), depth(T, M).
twins(0, leaf) :- !.
twins(N, node(T, N, T)) :- M is N-1, twins(M, T).
depth(leaf, 0) :- !.
depth(node(T, _, _), N) :- depth(T, M), N is M+1.
% the holes of one structure filled with a long one, from either end, also
% with an open part in between
work(fill, N) :- length(H, N), build(N, L), K = k(H), none(K), fills(H, L), none(K).
fills([], _).
fills([X|Xs], L) :- X = g(L), fills(Xs, L).
work(back, N) :- length(H, N), build(N, L), K = k(H), none(K), backs(H, L).
backs([], _).
backs([X|Xs], L) :- backs(Xs, L), X = g(L).
work(between, N) :- length(H, N), build(N, L), betweens(H, L).
betweens([], _).
betweens([X|Xs], L) :- M = m(Y), X = f(M), Y = g(L), betweens(Xs, L).
% an open environment extended at its end with a long shared value
work(env, N) :- build(N, V), envs(N, E, E, V).
envs(0, _, _, _) :- !.
envs(N, E, T, V) :- T = [N-V|T1], wrap(E, _), N1 is N-1, envs(N1, E, T1, V).
% a queue as a difference list
work(queue, N) :- queue(N, B-B, _).
queue(0, Q, Q) :- !.
queue(N, F-[N|B], Q) :- N1 is N-1, queue(N1, F-B, Q).
% two open structures joined in turn both ways under backtracking
work(flip, N) :- length(A, N), length(B, N), A = [X|_], B = [Y|_], flips(N, X, Y, A, B).
flips(0, _, _, _, _) :- !.
flips(N, X, Y, A, B) :- \+ \+ X = g(B), \+ \+ Y = g(A), N1 is N-1, flips(N1, X, Y, A, B).
% a tree of calls that returns its leaves through an accumulator
work(tree, N) :- D is ceiling(log(N)/log(2)), leaves(D, L, []), none(L).
leaves(0, [_|T], T) :- !.
leaves(D, L, T) :- D1 is D-1, leaves(D1, L, M), leaves(D1, M, T).
% retries over a big open term: known before the choice, from findall/3, built
% cell by cell, first used after the choice, and copied after it
work(known, N) :- length(L, N), ( between(1, N, _), same(X, g(L)), none(X), fail ; true ).
work(found, N) :- findall(_-_, between(1, N, _), L), ( between(1, N, _), same(X, g(L)), none(X), fail ; true ).
work(cells, N) :- open(N, L), ( between(1, N, _), same(X, g(L)), none(X), fail ; true ).
work(fresh, N) :- length(L, N), ( between(1, N, I), T = t(I, L, _), same(X, g(T)), none(X), fail ; true ).
work(later, N) :- M is N // 8, functor(T, t, M), ( between(1, M, _), same(X, g(T)), none(X), fail ; true ).
work(under, N) :- length(L, N), member(_, [a,b]), copy_term(L, M), ( between(1, N, _), same(X, g(M)), none(X), fail ; true ), !.
% a closed part of a clause costs the same at each use, however large it is:
% a fact, one with a variable, what a body unifies or passes on, and the
% clause that clause/2 finds
:- dynamic fact/1, fact/2, unifies/1, passes/1.
work(fact, N) :- uses(N, L, fact(L), fact(_)).
work(open_fact, N) :- uses(N, L, fact(_, L), fact(_, _)).
work(unified, N) :- uses(N, L, (unifies(X) :- X = L), unifies(_)).
work(passed, N) :- uses(N, L, (passes(X) :- same(X, f(L))), passes(_)).
work(clause, N) :- uses(N, L, fact(L), clause(fact(_), true)).
uses(N, L, Clause, Goal) :-
    build(N, L), assertz(Clause, Ref), M is N // 250,
    ( between(1, M, _), call(Goal), fail ; erase(Ref) ).
% rules with => that take a list apart, and one of many rules
work(rules, N) :- build(N, L), marks(L, R), length(R, N).
marks([X|T], R), X \== a => R = [other|R1], marks(T, R1).
marks([X|T], R) => R = [X|R1], marks(T, R1).
marks([], R) => R = [].
:- dynamic chosen/1.
work(chosen, N) :-
    M is N // 8, forall(between(1, M, I), assertz((chosen(I) => true))),
    forall(between(1, M, I), chosen(I)), retractall(chosen(_)).
% Each insert changes the predicate. A selective read through either
% input should still cost less than scanning every earlier fact.
:- dynamic added/3.
work(first_key, N) :- M is N // 8, insert_many(M, first), retractall(added(_,_,_)).
work(second_key, N) :- M is N // 8, insert_many(M, second), retractall(added(_,_,_)).
insert_many(0, _) :- !.
insert_many(N, By) :-
    assertz(added(N,N,v(N))),
    ( By == first -> once(added(N,_,v(N))) ; once(added(_,N,v(N))) ),
    M is N-1, insert_many(M, By).
% the name, the arguments and the length of short terms with a big part
work(top, N) :-
    build(N, L), T = f(L),
    ( between(1, N, _), compound_name_arity(T, _, _), compound_name_arguments(T, _, _),
      T =.. [_|As], length(As, 1), fail ; true ).

% a character of a text by its position, however long the text is
work(text, N) :-
    D is ceiling(log(N)/log(2)) + 3, doubled(D, "aé", S), M is N // 25,
    forall(between(1, M, I), ( P is 300 * I, string_code(P, S, 0'é), sub_string(S, P, 1, _, "a") )).
doubled(0, S, S) :- !.
doubled(D, S0, S) :- string_concat(S0, S0, S1), D1 is D-1, doubled(D1, S1, S).

seconds(W, N, S) :-
    statistics(cputime, A), ( \+ \+ work(W, N) -> true ; throw(fails(W, N)) ),
    statistics(cputime, B), S is B - A.
fastest(W, N, S) :- seconds(W, N, A), seconds(W, N, B), S is min(A, B).
growth(W, R) :- fastest(W, 8000, A), fastest(W, 256000, B), R is B / max(A, 0.001).
% Other work on the machine can slow a run down: what is too slow three times.
slow(W, R) :-
    clause(work(W, _), _), \+ ( between(1, 2, _), growth(W, Q), Q < 32 ** 1.5 ),
    growth(W, R), R >= 32 ** 1.5.
:- initialization((
    findall(W-R, slow(W, R), Ws),
    ( Ws == [] -> write('PASS: bindings to big terms take time linear in what they mention'), nl
    ; write('FAIL: '), write(Ws), nl, halt(1) ), halt )).
