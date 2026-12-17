:- module(random, [random/1, random/3, random_between/3, random_member/2]).

random(X) :- '$host_service'(random(X)).
random_between(Lo, Hi, X) :- '$host_service'(random_between(Lo, Hi, X)).
random(Lo, Hi, X) :-
    ( integer(Lo), integer(Hi) -> End is Hi-1, random_between(Lo, End, X)
    ; Lo < Hi, random(R), X is Lo + (Hi-Lo)*R ).
random_member(X, Xs) :- length(Xs, N), random_between(1, N, I), lists:nth1(I, Xs, X).
