/* $X in a query stands for the last value of X in an answer. */
:- module(system_prompt_variables, [print_toplevel_variables/0, verbose_expansion/1,
                                    '$with_old_answers'/4, '$keep_answer'/1]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(error)).
:- multifile prolog:error_message//1.
prolog:error_message(existence_error(answer_variable, Name)) -->
    [ '$~w was not bound by a previous query'-[Name] ].

/* The names that have a value, the last one first, and the values are global
 * variables. If the flag toplevel_mode is recursive then a value is the term
 * of the answer itself, and is forgotten at the end of the prompt; otherwise
 * it is a copy. */
kept(Names) :- ( nb_current('$answers', Names0) -> Names = Names0 ; Names = [] ).

key(Name, Key) :- atom_concat('$answer ', Name, Key).

/* '$keep_answer'(+Bindings): what an answer says replaces what is known. */
'$keep_answer'(Bindings) :-
    current_prolog_flag(toplevel_mode, Mode),
    kept(Names0),
    foldl(keep(Mode), Bindings, Names0, Names),
    (   Mode == recursive -> b_setval('$answers', Names) ; nb_setval('$answers', Names)   ).

/* A value that is larger than the flag toplevel_var_size is forgotten. */
keep(Mode, Name=Value, Names0, Names) :-
    (   var(Value), \+ attvar(Value) -> Names = Names0
    ;   key(Name, Key),
        exclude(==(Name), Names0, Names1),
        (   Mode == recursive -> b_setval(Key, Value), Names = [Name|Names1]
        ;   term_size(Value, Size),
            current_prolog_flag(toplevel_var_size, Most),
            (   Size > Most -> nb_setval(Key, []), Names = Names1
            ;   nb_setval(Key, Value), Names = [Name|Names1]
            )
        )
    ).

/* '$with_old_answers'(+Query, +Names, -Query1, -Names1): Names has the variables
 * of the query as Name=Variable. A variable that is only behind a dollar sign
 * is none of the query. */
'$with_old_answers'(Query, Names, Query1, Names1) :-
    kept(Kept),
    (   replaced(Query, Names-Kept, Query0, Old, []), Old \== []
    ->  Query1 = Query0,
        term_variables(Query0, Variables),
        include(used(Variables), Names, Used),
        append(Used, Old, Names1)
    ;   Query1 = Query, Names1 = Names
    ).

used(Variables, _=Variable) :- member(X, Variables), X == Variable, !.

replaced(Term, Known, Term1, Old0, Old) :-
    (   \+ compound(Term) -> Term1 = Term, Old0 = Old
    ;   Term = $(Variable), var(Variable), Known = Names-Kept, member(Name=X, Names), X == Variable
    ->  (   memberchk(Name, Kept) -> value(Name, Term1), Old0 = [Name=Term1|Old]
        ;   existence_error(answer_variable, Name)
        )
    ;   compound_name_arguments(Term, Name, Arguments),
        replaced_all(Arguments, Known, Arguments1, Old0, Old),
        compound_name_arguments(Term1, Name, Arguments1)
    ).

replaced_all([], _, [], Old, Old).
replaced_all([X|Xs], Known, [Y|Ys], Old0, Old) :-
    replaced(X, Known, Y, Old0, Old1),
    replaced_all(Xs, Known, Ys, Old1, Old).

value(Name, Value) :-
    key(Name, Key), b_getval(Key, Value0),
    (   current_prolog_flag(toplevel_mode, recursive) -> Value = Value0
    ;   copy_term(Value0, Value)
    ).

/* It fails once it has printed them. */
print_toplevel_variables :-
    kept(Names),
    (   Names == [] -> format('No defined toplevel variables~n')
    ;   forall(( member(Name, Names), key(Name, Key), b_getval(Key, Value) ),
               format('$~w =~t~12|~p~n', [Name, Value])),
        fail
    ).

/* No answer shows the difference, as in SWI-Prolog. */
verbose_expansion(OnOff) :-
    (   var(OnOff) -> OnOff = on
    ;   OnOff == on -> true
    ;   OnOff == off
    ).
