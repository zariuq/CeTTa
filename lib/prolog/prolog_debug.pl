/* Spy points and traps: where the debugger starts to ask.
 *
 *     ?- spy(area/2).                     at each call of area/2
 *     ?- trap(type_error(_, _)).          where such an error is raised
 *     ?- debugging.                       what is set
 */
:- module(prolog_debug_tools, [debugging/0, spy/1, nospy/1, nospyall/0, trap/1, notrap/1]).
:- autoload(library(error), [must_be/2, existence_error/2, instantiation_error/1, type_error/2]).
:- autoload(library(lists), [member/2]).
:- meta_predicate spy(:), nospy(:).
:- multifile prolog:message//1, prolog:prolog_exception_hook/5.
:- dynamic trapped/2, hook/1, prolog:prolog_exception_hook/5.

/* spy(:Spec), nospy(:Spec): Spec is Name, Name/Arity, Name//Arity or a list of them. */
spy(Spec) :-
    use_module(library(prolog_breakpoints), []),
    predicates(Spec, Heads), '$spy_points'(Before),
    forall(member(Head, Heads), spied(Head, Before)), debug.
spied(Head, Before) :-
    (   \+ ( member(Known, Before), Known =@= Head )
    ->  '$spy_point'(Head, all), print_message(informational, spy(Head))
    ;   print_message(informational, already_spying(Head))
    ).
nospy(Spec) :-
    predicates(Spec, Heads), '$spy_points'(Points),
    forall(( member(Head, Points), member(Named, Heads), Named =@= Head ), spied_no_more(Head)).
nospyall :- '$spy_points'(Points), forall(member(Head, Points), spied_no_more(Head)), '$clear_spies'.
spied_no_more(Head) :- '$spy_point'(Head, off), print_message(informational, nospy(Head)).

/* predicates(:Spec, -Heads): each is Module:Head, where Module defines the predicate. */
predicates(Spec, Heads) :-
    strip_module(Spec, Module, Plain),
    (   var(Plain) -> instantiation_error(Plain)
    ;   is_list(Plain) -> findall(Head, ( member(One, Plain), predicates(Module:One, Some), member(Head, Some) ), Heads)
    ;   Plain = Name/Arity -> indicated(Module, Name, Arity, Heads)
    ;   Plain = Name//Count -> must_be(nonneg, Count), Arity is Count+2, indicated(Module, Name, Arity, Heads)
    ;   atom(Plain) -> indicated(Module, Plain, _, Heads)
    ;   type_error(predicate_indicator, Plain)
    ).
indicated(Module, Name, Arity, Heads) :-
    must_be(atom, Name), ( var(Arity) -> true ; must_be(nonneg, Arity) ),
    findall(Home:General,
            (   (   integer(Arity) -> functor(Head, Name, Arity), predicate_property(Module:Head, visible)
                ;   current_predicate(Name, Module:Head)
                ),
                functor(Head, Name, N), functor(General, Name, N),
                (   predicate_property(Module:General, imported_from(Home)) -> true
                ;   predicate_property(Module:General, built_in) -> Home = system
                ;   Home = Module
                )
            ), Heads),
    ( Heads == [] -> existence_error(procedure, Name/Arity) ; true ).

/* trap(+Formal): debug mode is on from now, and where an exception error(Formal, _) is raised, the
 * debugger starts. notrap(+Formal) takes back the traps that unify. */
trap(Formal) :-
    flag('$traps', N, N+1), Number is N+1, atom_concat(ex, Number, Id),
    asserta(trapped(Id, Formal)),
    (   hook(_) -> true
    ;   assertz((prolog:prolog_exception_hook(Ball, _, _, _, Debug) :- prolog_debug_tools:stops(Ball, Debug)), Ref),
        assertz(hook(Ref))
    ),
    print_message(informational, trap(Id, error(Formal, _), true, true)), debug.
stops(error(Formal, _), true) :- \+ \+ trapped(_, Formal), trace, fail.
notrap(Formal) :-
    findall(exception(Id, error(Formal, _), true, true), retract(trapped(Id, Formal)), Traps),
    ( trapped(_, _) -> true ; forall(retract(hook(Ref)), erase(Ref)) ),
    print_message(informational, notrap(Traps)).

debugging :-
    current_prolog_flag(debug, Debug), print_message(informational, debugging(Debug, [])),
    '$spy_points'(Points),
    ( ( Debug == true ; Points \== [] ) -> print_message(informational, spying(Points)) ; true ),
    findall(exception(Id, error(Formal, _), true, true), trapped(Id, Formal), Traps),
    print_message(informational, trapping(Traps)).

prolog:message(debugging(Debug, _)) --> [ 'Debug mode is ~w'-[Debug] ].
prolog:message(spy(Head)) --> [ 'New spy point on ' ], reference(Head).
prolog:message(already_spying(Head)) --> [ 'Already spying ' ], reference(Head).
prolog:message(nospy(Head)) --> [ 'Removed spy point from ' ], reference(Head).
prolog:message(spying(Points)) -->
    ( { Points == [] } -> [ 'No spy points' ] ; [ 'Spy points (see spy/1) on:' ], points(Points) ).
prolog:message(trap(_, Error, _, _)) --> [ 'Installed trap for exception ' ], exception(Error).
prolog:message(notrap(Traps)) -->
    ( { Traps == [] } -> [ 'No matching traps' ] ; [ 'Removed traps from exceptions' ], traps(Traps) ).
prolog:message(trapping(Traps)) -->
    ( { Traps == [] } -> [ 'No exception traps' ] ; [ 'Exception traps on' ], traps(Traps) ).

reference(Head) --> '$messages':predicate_reference(Head).
points([]) --> [].
points([Head|Heads]) --> [ nl, '    ' ], '$definition'(Head), points(Heads).
traps([]) --> [].
traps([exception(_, Error, _, _)|Traps]) --> [ nl, '  ' ], exception(Error), traps(Traps).
exception(Error) --> { copy_term(Error, Shown, _), numbervars(Shown, 0, _, [singletons(true)]) },
    [ '~W'-[Shown, [quoted(true), numbervars(true)]] ].
