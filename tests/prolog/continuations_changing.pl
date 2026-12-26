% The laws of continuations.pl in a program that changes terms in their places, and what comes back to
% alternatives that the end of a condition has decided about, after their neighbours were used again.
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.
changes(C) :- arg(1, C, N0), N is N0+1, nb_setarg(1, C, N).
counted(G, N) :- C = c(0), ( G, changes(C), fail ; arg(1, C, N) ).

:- dynamic log/1.
note(X) :- assertz(log(X)).
lim(G) :- C = c(0), G, arg(1, C, N0), N is N0+1, nb_setarg(1, C, N).
h(G, R) :- reset(G, op(X), C), ( C == 0 -> R = done ; catch(( member(X, [1, 2]), h(C, R) ), err(E), ( note(c(E)), R = caught(E) )) ).
q(P, Q) :- ( shift(op(_)) -> note(_) ; fail ), Q = P.
b(I, R) :- h(( q(0, _), V = f(I), throw(err(V)) ), R).
again_and_again(0) :- !.
again_and_again(I) :- b(I, R), ( R == caught(f(I)) -> true ; nb_getval(wrong, N0), N is N0+1, nb_setval(wrong, N) ), J is I-1, again_and_again(J).
law(( between(1, 300, I), b(I, R), R \== caught(f(I)) ), I-R, []) :- has_goals.
law(( nb_setval(wrong, 0), again_and_again(300), nb_getval(wrong, N) ), N, [0]) :- has_goals.

% The memory of what is given up is used again at once.
churn(N) :- ( between(1, N, _), length(L, 40), maplist(=(f(0, g(1), "text")), L), fail ; true ).
twice(G) :- reset(G, turn(X), C), ( C == 0 -> true ; member(X, [1, 2]), churn(2), twice(C) ).
turn(X) :- shift(turn(X)).
goes(1, 2) :- ( turn(_), member(_, [p, q]) -> churn(2) ; churn(2), fail ), turn(_), churn(2).
goes(2, 4) :- member(_, [p, q]), ( turn(X), churn(2), X > 1 -> member(_, [r, s]), churn(1), ( turn(_) -> churn(2) ; true ) ; churn(2) ), !.
% SWI-Prolog loses the second element here.
goes(3, 4) :- ( member(_, [p, q]), turn(_) *-> churn(2) ; churn(2) ).
goes(4, 8) :- member(_, [p, q]), ( turn(X), X =:= 2 -> churn(3) ; churn(1) ), member(_, [r, s]), churn(1), turn(Y), churn(1), ( Y =:= 1 -> churn(1) ; churn(2) ).
law(( clause(goes(I, N), _), ( I =\= 3 ; has_goals ), counted(twice(goes(I, _)), M), garbage_collect, counted(twice(goes(I, _)), K), M-K \== N-N ),
    I-N-M-K, []).

:- include(continuations).
