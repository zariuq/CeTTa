:- use_module(laws).
:- use_module(library(coinduction)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Goals that hold if they are a part of themselves. */

:- coinductive ones/1.
ones([1|T]) :- ones(T).

:- coinductive stream/1, nat/1.
stream([H|T]) :- nat(H), stream(T).
nat(0).
nat(s(N)) :- nat(N).

:- coinductive odd_even/1, even_odd/1.
odd_even([1|T]) :- even_odd(T).
even_odd([2|T]) :- odd_even(T).

:- coinductive first/2.
first([X|_], X) :- !.
first([_|T], X) :- first(T, X).


/* An automaton that reads an infinite word and comes by its state 2 again and again. */
:- coinductive word/2.
word(1, [a|W]) :- word(2, W).
word(2, [b|W]) :- word(1, W).

some(Goal, Number, Template, Answers) :- findall(Template, limit(Number, Goal), Answers).
:- meta_predicate some(0, +, ?, -).
limit(Number, Goal) :-
    Count = c(0), Goal, arg(1, Count, N0), N is N0+1, nb_setarg(1, Count, N),
    ( N >= Number -> ! ; true ).
law(( A = [1|A], B = [1, 1, 1|B], C = [1, 2|C], member(X, [A, B, C, [1], [1, 1|foo], foo]),
     ( ones(X) -> R = yes ; R = no ) ), R, [yes, yes, no, no, no, no]).
law(( some(ones(X), 3, X, L), last(L, Y), Y = [A, B, C, D|_] ), [A, B, C, D], [[1, 1, 1, 1]]).
law(( A = [0, s(0)|A], S = s(S), member(X, [A, [0, s(a)|A], [S|A], [0, 1|A]]),
     ( stream(X) -> R = yes ; R = no ) ), R, [yes, no, yes, no]).
law(( A = [1, 2|A], B = [2|A], C = [1, 2, 2|C], member(X, [A, B, C]),
     ( odd_even(X) -> R = yes ; even_odd(X) -> R = other ; R = no ) ), R, [yes, other, no]).
law(( A = [a, b|A], B = [c|B], member(X, [A, B, []]), member(Y, [a, b, c]),
     ( first(X, Y) -> R = yes ; R = no ) ), R, [yes, yes, yes, yes, yes, yes, no, no, no]).
law(( once(word(1, W)), W = [A, B, C, D|_] ), [A, B, C, D], [[a, b, a, b]]).
law(( catch(coinductive(p/1), error(E, _), true) ), E, [context_error(nodirective, (coinductive p/1))]).

/* What went before a goal, but is over, does not count. */
law(( A = [1|A], once(ones(A)), ( ones([1]) -> R = yes ; R = no ),
     ( \+ ones([1, 2]) -> S = no ; S = yes ) ), R-S, [no-no]).
law(( A = [1|A], ( once(ones(A)), ones([1, 1]) -> R = yes ; R = no ) ), R, [no]).

:- initialization(( check_laws(coinductive_goals), halt )).
