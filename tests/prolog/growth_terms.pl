% Growth of CPU time with the size of the terms that bindings mention. As in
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
% the name, the arguments and the length of short terms with a big part
work(top, N) :-
    build(N, L), T = f(L),
    ( between(1, N, _), compound_name_arity(T, _, _), compound_name_arguments(T, _, _),
      T =.. [_|As], length(As, 1), fail ; true ).

seconds(W, N, S) :- statistics(cputime, A), \+ \+ work(W, N), statistics(cputime, B), S is B - A.
fastest(W, N, S) :- seconds(W, N, A), seconds(W, N, B), S is min(A, B).
slow(W, R) :-
    clause(work(W, _), _), fastest(W, 8000, A), fastest(W, 256000, B),
    R is B / max(A, 0.001), R >= 32 ** 1.5.
:- initialization((
    findall(W-R, slow(W, R), Ws),
    ( Ws == [] -> write('PASS: bindings to big terms take time linear in what they mention'), nl
    ; write('FAIL: '), write(Ws), nl, halt(1) ), halt )).
