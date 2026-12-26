:- module(system_attributes, [
    get_attrs/2, put_attrs/2, copy_term/4, copy_term_nat/4, call_residue_vars/2,
    '$described_copy'/3, '$described_goal'/2
]).
:- autoload(library(lists)).

/* The attributes of a variable as att(Module, Value, Others), the first one
 * put on it first. */
get_attrs(Variable, Attributes) :-
    attvar(Variable),
    '$waiting'(Variable, Goals),
    chain(Goals, Variable, [], Attributes).

chain([], _, _, []).
chain([Goal|Goals], Variable, Last, Attributes) :-
    (   attribute(Goal, Owner, Module), Owner == Variable, Module \== Last
    ->  get_attr(Variable, Module, Value),
        Attributes = att(Module, Value, Rest),
        chain(Goals, Variable, Module, Rest)
    ;   chain(Goals, Variable, Last, Attributes)
    ).

attribute(put_attr(Variable, Module, _), Variable, Module).
attribute(freeze(Variable, _), Variable, freeze).

put_attrs(Variable, Attributes) :-
    ( var(Variable) -> true ; throw(error(uninstantiation_error(Variable), _)) ),
    del_attrs(Variable), put_all(Attributes, Variable).

put_all([], _).
put_all(att(Module, Value, Rest), Variable) :- put_attr(Variable, Module, Value), put_all(Rest, Variable).

/* Rename only the variables of VarsIn. The others are copied as plain
 * variables and then identified with themselves, which wakes nothing. */
copy_term(VarsIn, Term, VarsOut, Copy) :-
    term_variables(VarsIn, Renamed),
    attributes(Renamed, Attributes),
    renamed(Renamed, VarsIn-(Term-Attributes), VarsOut-(Copy-Again)),
    attach(Again).
copy_term_nat(VarsIn, Term, VarsOut, Copy) :-
    term_variables(VarsIn, Renamed),
    renamed(Renamed, VarsIn-Term, VarsOut-Copy).

renamed(Renamed, Term, Copy) :-
    term_variables(Renamed-Term, All),
    rest(Renamed, All, Kept),
    copy_term_nat(Kept-Term, Kept-Copy).

/* What follows a prefix of a list of variables. */
rest([], Rest, Rest).
rest([_|Xs], [_|Ys], Rest) :- rest(Xs, Ys, Rest).

attributes([], []).
attributes([Variable|Variables], Attributes) :-
    ( get_attrs(Variable, Chain) -> Attributes = [Variable-Chain|Rest] ; Attributes = Rest ),
    attributes(Variables, Rest).
attach([]).
attach([Variable-Chain|Attributes]) :- put_attrs(Variable, Chain), attach(Attributes).

/* The variables that got or changed an attribute while Goal ran, and still
 * have one. */
:- meta_predicate call_residue_vars(0, -).
call_residue_vars(Goal, Variables) :-
    '$residue_mark'(Mark),
    call(Goal),
    '$residue_variables'(Mark, Variables).

/* A module can describe its attribute by the goals of attribute_goals//1.
 * They may bind variables or change attributes, so a term is described that is
 * copied afterwards and then forgotten. What the goals of one variable say of
 * another, whose attribute they take away, is not said twice. */
'$described_copy'(Term-Waiting, Copy, Goals) :-
    findall(Term-Found, described(Waiting, Found), [Result]),
    copy_term_nat(Result, Copy-Goals).

'$described_goal'(Waiting, Goal) :-
    term_variables(Waiting, Variables),
    '$described_copy'(Variables-Waiting, Copies, Found),
    of_variables(Copies, Variables),
    sort(Found, Goals),
    conjunction(Goals, Goal).

/* The goals speak of the variables themselves. What such a goal has bound to a
 * value is bound in the copy only. */
of_variables([], []).
of_variables([Copy|Copies], [Variable|Variables]) :-
    ( nonvar(Copy) -> true ; Copy = Variable ),
    of_variables(Copies, Variables).

conjunction([], true).
conjunction([Goal|Goals], All) :- conjunction(Goals, Goal, All).
conjunction([], Goal, Goal).
conjunction([Next|Goals], Goal, (Goal, All)) :- conjunction(Goals, Next, All).

described([], []).
described([Goal|Goals], All) :-
    (   Goal = put_attr(Variable, Module, _)
    ->  (   \+ get_attr(Variable, Module, _) -> All = Rest
        ;   current_predicate(Module:attribute_goals/3),
            phrase(Module:attribute_goals(Variable), Found)
        ->  append(Found, Rest, All)
        ;   All = [Goal|Rest]
        )
    ;   All = [Goal|Rest]
    ),
    described(Goals, Rest).
