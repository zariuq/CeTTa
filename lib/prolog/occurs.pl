:- module(occurs, [sub_term/2, sub_var/2, contains_term/2, contains_var/2, free_of_term/2, free_of_var/2,
                   occurrences_of_term/3, occurrences_of_var/3, sub_term_shared_variables/3]).
:- autoload(library(aggregate), [aggregate_all/3]).

% Every occurrence that unifies with X, or that is X, in preorder.
sub_term(X, Term) :- part(Term, Part), X = Part.
sub_var(X, Term) :- part(Term, Part), X == Part.
part(Term, Term).
part(Term, Part) :-
    compound(Term), compound_name_arity(Term, _, N),
    between(1, N, I), arg(I, Term, Arg), part(Arg, Part).

contains_term(X, Term) :- sub_term(X, Term), !.
contains_var(X, Term) :- sub_var(X, Term), !.
free_of_term(X, Term) :- \+ sub_term(X, Term).
free_of_var(X, Term) :- \+ sub_var(X, Term).
occurrences_of_term(X, Term, N) :- aggregate_all(count, sub_term(X, Term), N).
occurrences_of_var(X, Term, N) :- aggregate_all(count, sub_var(X, Term), N).

% The variables of Sub that also occur in Term outside the first occurrence of Sub.
sub_term_shared_variables(Sub, Term, Shared) :-
    outside(Term, Sub, before, _, Parts, []),
    term_variables(Sub, Vars), term_variables(Parts, Others),
    present(Vars, Others, Shared).
outside(Term, Sub, before, after, Parts, Parts) :- Term == Sub, !.
outside(Term, Sub, before, State, Parts, End) :-
    compound(Term), !,
    compound_name_arguments(Term, _, Args), all_outside(Args, Sub, before, State, Parts, End).
outside(Term, _, State, State, [Term|End], End).
all_outside([], _, State, State, Parts, Parts).
all_outside([X|Xs], Sub, State0, State, Parts, End) :-
    outside(X, Sub, State0, State1, Parts, More), all_outside(Xs, Sub, State1, State, More, End).
present([], _, []).
present([V|Vs], Others, Shared) :-
    ( contains_var(V, Others) -> Shared = [V|More] ; Shared = More ), present(Vs, Others, More).
