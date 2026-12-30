/* What numbervars/1 and numbervars/3, which are built-ins, did to a term is undone in a copy of it. */
:- module(varnumbers, [numbervars/1, varnumbers/2, varnumbers/3, max_var_number/3, varnumbers_names/3]).
:- autoload(library(error), [domain_error/2]).

/* varnumbers(+Term, +Start, -Copy): '$VAR'(N) becomes a variable where N is an integer from Start on.
 * The variables of the term stay in the copy. */
varnumbers(Term, Copy) :- varnumbers(Term, 0, Copy).
varnumbers(Term, Start, Copy) :-
    Least is Start, copied(Term, Least, Copy0, Pairs), one_for_each(Pairs, _), Copy = Copy0.

/* varnumbers_names(+Term, -Copy, -Bindings): Bindings has X = Variable for each '$VAR'(X). */
varnumbers_names(Term, Copy, Bindings) :-
    copied(Term, any, Copy0, Pairs), one_for_each(Pairs, Bindings0),
    Copy = Copy0, Bindings = Bindings0.

/* copied(+Term, +Least, -Copy, -Pairs): there is a new variable for each '$VAR'(X) that is met, in the
 * pair X-Variable. */
copied(Term, Least, Copy, Pairs) :-
    ( acyclic_term(Term) -> copy(Term, Least, Copy, Pairs, []) ; domain_error(acyclic_term, Term) ).
copy(Term, Least, Copy, Pairs0, Pairs) :-
    (   \+ compound(Term) -> Copy = Term, Pairs = Pairs0
    ;   Term = [Head|Tail]
    ->  Copy = [Head1|Tail1], copy(Head, Least, Head1, Pairs0, Pairs1),
        copy(Tail, Least, Tail1, Pairs1, Pairs)
    ;   Term = '$VAR'(X), numbered(Least, X) -> Pairs0 = [X-Copy|Pairs]
    ;   compound_name_arity(Term, Name, Arity), compound_name_arity(Copy, Name, Arity),
        copy_arguments(0, Arity, Term, Least, Copy, Pairs0, Pairs)
    ).
copy_arguments(Arity, Arity, _, _, _, Pairs, Pairs) :- !.
copy_arguments(I0, Arity, Term, Least, Copy, Pairs0, Pairs) :-
    I is I0+1, arg(I, Term, Argument), arg(I, Copy, New),
    (   I =:= Arity -> copy(Argument, Least, New, Pairs0, Pairs)
    ;   copy(Argument, Least, New, Pairs0, Pairs1),
        copy_arguments(I, Arity, Term, Least, Copy, Pairs1, Pairs)
    ).
numbered(Least, X) :- ( Least == any -> true ; integer(X), X >= Least ).

/* The variables that belong to one X become one. */
one_for_each(Pairs, Bindings) :- keysort(Pairs, Sorted), one_for_each_(Sorted, Bindings).
one_for_each_([], []).
one_for_each_([X-Variable|Pairs], [X=Variable|Bindings]) :-
    the_same(Pairs, X, Variable, Pairs1), one_for_each_(Pairs1, Bindings).
the_same(Pairs, X, Variable, Rest) :-
    (   Pairs = [Y-Other|Pairs1], Y == X -> Other = Variable, the_same(Pairs1, X, Variable, Rest)
    ;   Rest = Pairs
    ).

/* max_var_number(+Term, +Start, -Max): the largest N of '$VAR'(N), or Start if none is larger. */
max_var_number(Term, Start, Max) :-
    ( acyclic_term(Term) -> largest(Term, Start, Max0) ; domain_error(acyclic_term, Term) ), Max = Max0.
largest(Term, Max0, Max) :-
    (   \+ compound(Term) -> Max = Max0
    ;   Term = [Head|Tail] -> largest(Head, Max0, Max1), largest(Tail, Max1, Max)
    ;   Term = '$VAR'(N), integer(N) -> Max is max(Max0, N)
    ;   compound_name_arity(Term, _, Arity), largest_argument(0, Arity, Term, Max0, Max)
    ).
largest_argument(Arity, Arity, _, Max, Max) :- !.
largest_argument(I0, Arity, Term, Max0, Max) :-
    I is I0+1, arg(I, Term, Argument),
    (   I =:= Arity -> largest(Argument, Max0, Max)
    ;   largest(Argument, Max0, Max1), largest_argument(I, Arity, Term, Max1, Max)
    ).
