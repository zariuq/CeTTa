:- module(when, [when/2]).
:- autoload(library(error)).

/* Call Goal as soon as Condition holds. What is left of the condition waits
 * for the variables that can settle it. */
:- meta_predicate when(+, 0).
when(Condition, Goal) :-
    left(Condition, Condition, Rest, Variables),
    (   Rest == true
    ->  call(Goal)
    ;   '$suspend'(when:when(Rest, Goal), Variables)
    ).

left(Condition, _, _, _) :- var(Condition), !, instantiation_error(Condition).
left(nonvar(X), _, Rest, Variables) :- !,
    ( nonvar(X) -> Rest = true ; Rest = nonvar(X), Variables = [X] ).
left(ground(X), _, Rest, Variables) :- !,
    ( ground(X) -> Rest = true ; Rest = ground(X), nonground(X, First), Variables = [First] ).
left(?=(X, Y), _, Rest, Variables) :- !,
    ( ?=(X, Y) -> Rest = true ; Rest = ?=(X, Y), unifiable(X, Y, Pairs), sides(Pairs, Variables) ).
left((A, B), Whole, Rest, Variables) :- !,
    left(A, Whole, RestA, VariablesA),
    left(B, Whole, RestB, VariablesB),
    (   RestA == true -> Rest = RestB, Variables = VariablesB
    ;   RestB == true -> Rest = RestA, Variables = VariablesA
    ;   Rest = (RestA, RestB), Variables = VariablesA
    ).
left((A ; B), Whole, Rest, Variables) :- !,
    left(A, Whole, RestA, VariablesA),
    (   RestA == true -> Rest = true
    ;   left(B, Whole, RestB, VariablesB),
        (   RestB == true -> Rest = true
        ;   Rest = (RestA ; RestB), term_variables(VariablesA-VariablesB, Variables)
        )
    ).
left(_, Whole, _, _) :- domain_error(when_condition, Whole).

/* The variables that the equations bind or refer to. */
sides([], []).
sides([X = Y|Pairs], [X|Variables]) :-
    ( var(Y) -> Variables = [Y|Rest] ; Variables = Rest ),
    sides(Pairs, Rest).
