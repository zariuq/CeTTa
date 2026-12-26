/* What is behind a name: the modules in which it is looked up, the predicates
 * that may have been meant by it, and the compounds that have it. */
:- module(system_names, [atom_prefix/2, default_module/2, dwim_predicate/2, current_functor/2]).
:- autoload(library(lists)).
:- meta_predicate dwim_predicate(:, -).

atom_prefix(Atom, Prefix) :- sub_atom(Atom, 0, _, _, Prefix).

/* The module itself, then what it imports from, in depth first. */
default_module(Module, Default) :-
    (   var(Module) -> throw(error(instantiation_error, _))
    ;   \+ atom(Module) -> throw(error(type_error(module, Module), _))
    ;   var(Default) -> visible_from(Module, Default)
    ;   visible_from(Module, Default) -> true
    ).
visible_from(Module, Module).
visible_from(Module, Default) :- import_module(Module, Import), visible_from(Import, Default).

/* The predicate itself, if it is there. If not, those with the same name and
 * arity in other modules, or else what differs only by a slip in the name. */
dwim_predicate(Spec, Meant) :-
    strip_module(Spec, Module, Head),
    (   nonvar(Head), Head = Any:Plain -> current_predicate(_, Any:Plain), !, Meant = Any:Plain
    ;   current_predicate(_, Module:Head) -> Meant = Module:Head
    ;   callable(Head),
        findall(Other, ( current_predicate(_, Other:Head), open_module(Other) ), Others),
        (   Others \== [] -> sort(Others, Modules), member(Other, Modules), Meant = Other:Head
        ;   functor(Head, Name, _),
            findall(Near, near(Name, Module, Near), Found), sort(Found, Sorted), member(Meant, Sorted)
        )
    ).

near(Name, Module, Default:Head) :-
    default_module(Module, Default),
    current_predicate(Other, Default:Head),
    dwim_match(Name, Other),
    (   sub_atom(Other, 0, _, _, $) -> current_prolog_flag(access_level, system) ; true   ).

open_module(Module) :-
    (   module_property(Module, class(system)) -> current_prolog_flag(access_level, system) ; true   ).

/* The collection before the next goal finds the functors that are in use. */
current_functor(Name, Arity) :-
    (   ( var(Name) ; atom(Name), Name \== [] ) -> true
    ;   throw(error(type_error(atom, Name), context(current_functor/2, _)))
    ),
    (   ( var(Arity) ; integer(Arity) ) -> true
    ;   throw(error(type_error(integer, Arity), context(current_functor/2, _)))
    ),
    '$hold_names',
    (   ( var(Name) ; var(Arity) ) -> '$current_functor'(Name, Arity)
    ;   '$current_functor'(Name, Arity) -> true
    ).
