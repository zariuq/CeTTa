/* Goals around a predicate. wrap_predicate/4 lets each call of a predicate run
 * a body in its place, and the body can call what it has replaced:
 *
 *     ?- wrap_predicate(area(Shape, A), show, Wrapped, ( Wrapped, writeln(Shape-A) )).
 */
:- module(prolog_wrap, [wrap_predicate/4, current_predicate_wrapper/4, unwrap_predicate/2]).
:- use_module(library(system/wrapping), [unwrap_predicate/2]).
:- use_module(library(system/table_wrappers), []).
:- autoload(library(lists), [member/2]).

:- meta_predicate
    wrap_predicate(:, +, -, 0),
    current_predicate_wrapper(:, -, -, -).

/* wrap_predicate(:Head, +Name, -Wrapped, +Body): a second wrapper with the same
 * name takes the place of the first, any other goes around those that are there. */
wrap_predicate(Head, Name, Wrapped, Body) :-
    '$wrap_predicate'(Head, Name, _, Wrapped, Body).

/* current_predicate_wrapper(:Head, -Name, -Wrapped, -Body): from the outermost
 * wrapper inwards. In Body the variable Wrapped stands for the call of what the
 * wrapper is around. */
current_predicate_wrapper(Qualified, Name, Wrapped, Body) :-
    '$wrapped_predicate'(Qualified, Wrappers),
    strip_module(Qualified, Module, Head),
    member(Name-Clause, Wrappers),
    '$wrapped_implementation'(Module:Head, Name, Under),
    clause(Module:Own, Body0, Clause),
    Head =.. [_|Arguments], Own =.. [_|Arguments],
    replaced(Body0, call(Under), Wrapped, Body).
current_predicate_wrapper(Qualified, table, Wrapped, Body) :-
    strip_module(Qualified, Module, Head),
    '$table_descriptor'(Module:Head, Closure, Kind),
    table_body(Kind, Closure, Module:Head, Wrapped, Body).

table_body(variant, C, H, W, '$tabling':start_tabling(C,H,W)).
table_body(subsumptive, C, H, W, '$tabling':start_subsumptive_tabling(C,H,W)).
table_body(abstract, C, H, W, '$tabling':start_abstract_tabling(C,H,W)).
table_body(mode(Columns), C, H, W, ((Free -> true ; Otherwise), '$tabling':start_moded_tabling(C,H,W,Key,Value))) :-
    '$tabling':key(H,Columns,Key,Value),
    (   integer(Columns)
    ->  Free = var(Value), Otherwise = '$tabling':'$uninstantiation_error'(Value)
    ;   Value =.. [_|Values], all_free(Values, Free), Otherwise = '$tabling':instantiated_moded_arg(Values)
    ).
all_free([Value], var(Value)) :- !.
all_free([Value|Values], (var(Value),Free)) :- all_free(Values, Free).

replaced(Term0, Old, New, Term) :-
    (   Term0 == Old -> Term = New
    ;   compound(Term0)
    ->  compound_name_arguments(Term0, Name, Arguments0),
        all_replaced(Arguments0, Old, New, Arguments),
        compound_name_arguments(Term, Name, Arguments)
    ;   Term = Term0
    ).

all_replaced([], _, _, []).
all_replaced([Term0|Terms0], Old, New, [Term|Terms]) :-
    replaced(Term0, Old, New, Term),
    all_replaced(Terms0, Old, New, Terms).
