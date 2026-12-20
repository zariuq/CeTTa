:- module(occurs, [sub_term/2]).

% Enumerate occurrences in preorder, retaining equal siblings.
sub_term(T, T).
sub_term(T, Node) :-
    compound(Node), functor(Node, _, Arity),
    child(1, Arity, Node, Part),
    sub_term(T, Part).

child(I, _, Node, Part) :- arg(I, Node, Part).
child(I, N, Node, Part) :- I < N, J is I + 1, child(J, N, Node, Part).
