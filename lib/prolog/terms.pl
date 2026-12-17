:- module(terms, [term_factorized/3]).

% Install the reference before visiting the children. A back edge then
% counts as another occurrence. Only repeated nodes need equations.
term_factorized(Term, Skeleton, Substitution) :-
    visit(Term, Ref, Nodes, Nodes, []),
    equations(Nodes, Bindings),
    Skeleton = Ref, Substitution = Bindings.

visit(T, T, _, End, End) :- \+ compound(T), !.
visit(T, Ref, Nodes, End, End) :- known(Nodes, T, Ref), !.
visit(T, Ref, Nodes, [node(T,Ref,Value,_)|Here], End) :-
    T =.. [F|Args],
    children(Args, Images, Nodes, Here, End),
    Value =.. [F|Images].

known(Nodes, T, Ref) :-
    nonvar(Nodes), Nodes = [node(X,R,_,Used)|Rest],
    ( T == X -> Used = repeated, Ref = R ; known(Rest, T, Ref) ).

children([], [], _, End, End).
children([X|Xs], [Y|Ys], Nodes, Here, End) :-
    visit(X, Y, Nodes, Here, Next),
    children(Xs, Ys, Nodes, Next, End).

equations([], []).
equations([node(_,Ref,Value,Used)|Nodes], Equations) :-
    ( var(Used) -> Ref = Value, Rest = Equations
    ; Equations = [Ref=Value|Rest] ),
    equations(Nodes, Rest).
