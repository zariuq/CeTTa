:- module(when, [when/2]).
:- autoload(library(error)).

/* Call Goal as soon as Condition holds. What is left of the condition waits
 * for the variables that can settle it. */
:- meta_predicate when(+, 0).
when(Condition, Goal) :-
    ( acyclic_term(Condition) -> Path = finite ; Path = [] ),
    left(Condition, Condition, Path, Rest, Variables),
    (   Rest == true
    ->  call(Goal)
    ;   '$suspend'(when:when(Rest, Goal), Variables)
    ).

/* A cycle in an inspected connective has no finite condition. Cycles
 * in data or in the unneeded branch of a disjunction are harmless. */
descend(finite, _, finite) :- !.
descend(Path, Condition, [Condition|Path]) :-
    ( ancestor(Path, Condition) -> type_error(acyclic_term, Condition) ; true ).

ancestor([C|_], Condition) :- C == Condition, !.
ancestor([_|Path], Condition) :- ancestor(Path, Condition).

left(Condition, _, _, _, _) :- var(Condition), !, instantiation_error(Condition).
left(nonvar(X), _, _, Rest, Variables) :- !,
    ( nonvar(X) -> Rest = true ; Rest = nonvar(X), Variables = [X] ).
left(ground(X), _, _, Rest, Variables) :- !,
    ( ground(X) -> Rest = true ; Rest = ground(X), nonground(X, First), Variables = [First] ).
left(?=(X, Y), _, _, Rest, Variables) :- !,
    ( ?=(X, Y) -> Rest = true ; Rest = ?=(X, Y), unifiable(X, Y, Pairs), sides(Pairs, Variables) ).
left((A, B), Whole, Path, Rest, Variables) :- !,
    descend(Path, (A, B), Below),
    left(A, Whole, Below, RestA, VariablesA),
    left(B, Whole, Below, RestB, VariablesB),
    (   RestA == true -> Rest = RestB, Variables = VariablesB
    ;   RestB == true -> Rest = RestA, Variables = VariablesA
    ;   Rest = (RestA, RestB), Variables = VariablesA
    ).
left((A ; B), Whole, Path, Rest, Variables) :- !,
    descend(Path, (A ; B), Below),
    left(A, Whole, Below, RestA, VariablesA),
    (   RestA == true -> Rest = true
    ;   left(B, Whole, Below, RestB, VariablesB),
        (   RestB == true -> Rest = true
        ;   Rest = (RestA ; RestB), term_variables(VariablesA-VariablesB, Variables)
        )
    ).
left(_, Whole, _, _, _) :- domain_error(when_condition, Whole).

/* The variables that the equations bind or refer to. */
sides([], []).
sides([X = Y|Pairs], [X|Variables]) :-
    ( var(Y) -> Variables = [Y|Rest] ; Variables = Rest ),
    sides(Pairs, Rest).
