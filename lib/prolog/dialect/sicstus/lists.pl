% A supplied length bounds both lists. With a free length either
% list can supply the bound.
:- module(sicstus_lists, [same_length/3]).
:- use_module(library(lists), [same_length/2]).

same_length(Xs,Ys,N) :-
    ( var(N) -> same_length(Xs,Ys), length(Xs,N)
    ; length(Xs,N), length(Ys,N) ).
