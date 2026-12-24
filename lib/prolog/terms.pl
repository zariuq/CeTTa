:- module(terms, [term_factorized/3, term_subsumer/3, variant/2, subsumes/2, subsumes_chk/2,
                  same_functor/2, same_functor/3, same_functor/4, mapargs/3,
                  mapsubterms/3, mapsubterms_var/3, foldsubterms/4, foldsubterms/5]).
:- autoload(library(apply)).
:- autoload(library(assoc)).
:- meta_predicate mapargs(2,?,?), mapsubterms(2,?,?), mapsubterms_var(2,?,?),
                  foldsubterms(3,?,?,?), foldsubterms(4,?,?,?,?).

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

variant(X, Y) :- X =@= Y.
subsumes_chk(General, Special) :- subsumes_term(General, Special).
subsumes(General, Special) :- subsumes_term(General, Special), General = Special.

% Both terms with the parts in which they differ replaced by variables, the same variable for the
% same pair of parts. Two cyclic terms come back to a pair of compounds that was met before.
term_subsumer(X, Y, General) :-
    ( cyclic_term(X), cyclic_term(Y) -> Remember = all ; Remember = differences ),
    empty_assoc(Met), general(X, Y, Remember, Met, _, General).
general(X, Y, Remember, Met0, Met, General) :-
    ( compound(X), compound(Y), compound_name_arity(X, F, N), compound_name_arity(Y, F, N) ->
      ( Remember = differences -> Met1 = Met0, Known = no
      ; get_assoc(X-Y, Met0, G) -> Known = yes, General = G, Met = Met0
      ; put_assoc(X-Y, Met0, General, Met1), Known = no ),
      ( Known = yes -> true
      ; compound_name_arguments(X, F, Xs), compound_name_arguments(Y, F, Ys),
        foldl(general_part(Remember), Xs, Ys, Gs, Met1, Met),
        compound_name_arguments(General, F, Gs) )
    ; X == Y -> General = X, Met = Met0
    ; get_assoc(X-Y, Met0, G) -> General = G, Met = Met0
    ; put_assoc(X-Y, Met0, General, Met) ).
general_part(Remember, X, Y, General, Met0, Met) :- general(X, Y, Remember, Met0, Met, General).

same_functor(X, Y) :- same_functor(X, Y, _, _).
same_functor(X, Y, N) :- same_functor(X, Y, _, N).
same_functor(X, Y, F, N) :- ( var(X), nonvar(Y) -> alike(Y, X, F, N) ; alike(X, Y, F, N) ).
alike(X, Y, F, N) :-
    ( compound(X) -> \+ atomic(Y), compound_name_arity(X, F, N), compound_name_arity(Y, F, N)
    ; functor(X, F, N), functor(Y, F, N) ).

mapargs(Goal, X, Y) :- same_functor(X, Y, N), map_arguments(1, N, Goal, X, Y).
map_arguments(I, N, Goal, X, Y) :-
    ( I > N -> true
    ; arg(I, X, A), arg(I, Y, B), call(Goal, A, B),
      J is I+1, map_arguments(J, N, Goal, X, Y) ).

mapsubterms(Goal, X, Y) :- foldsubterms(nonvar_mapped(Goal), X, Y, _, _).
mapsubterms_var(Goal, X, Y) :- foldsubterms(mapped(Goal), X, Y, _, _).
nonvar_mapped(Goal, X, Y, S, S) :- ( var(X) -> Y = X ; call(Goal, X, Y) ).
mapped(Goal, X, Y, S, S) :- call(Goal, X, Y).

% A part for which the goal fails is searched itself, a list element by element.
foldsubterms(Goal, X, S0, S) :-
    ( call(Goal, X, S0, S1) -> S = S1
    ; is_list(X) -> foldl(foldsubterms(Goal), X, S0, S)
    ; compound(X) -> compound_name_arguments(X, _, Xs), foldl(foldsubterms(Goal), Xs, S0, S)
    ; S = S0 ).
foldsubterms(Goal, X, Y, S0, S) :-
    ( call(Goal, X, Y, S0, S1) -> S = S1
    ; is_list(X) -> foldl(foldsubterms(Goal), X, Y, S0, S)
    ; compound(X) ->
      same_functor(X, Y), compound_name_arguments(X, _, Xs), compound_name_arguments(Y, _, Ys),
      foldl(foldsubterms(Goal), Xs, Ys, S0, S)
    ; Y = X, S = S0 ).
