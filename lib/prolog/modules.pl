/* Modules that exist while a goal runs. */
:- module(modules, [in_temporary_module/3, current_temporary_module/1]).
:- meta_predicate in_temporary_module(?, 0, 0).

/* in_temporary_module(?Module, :Setup, :Goal): both are found where they are written and run in Module,
 * which is a new one unless it has a name. In the end all that it defines or imports is gone. */
in_temporary_module(Module, Setup, Goal) :-
    ( var(Module) -> new_name(Module) ; true ),
    setup_call_cleanup(begin(Module), ( @(Setup, Module) -> @(Goal, Module) ), end(Module)).

/* The last one that was entered on the way here. */
current_temporary_module(Module) :- nb_current('$temporary_module', Module).

new_name(Module) :-
    Number is random(9223372036854775807), atom_concat('tmp-1-', Number, Module0),
    ( current_module(Module0) -> new_name(Module) ; Module = Module0 ).

begin(Module) :-
    (   \+ atom(Module)
    ->  refused(type_error(module_property, Module:class(temporary)), _)
    ;   module_property(Module, class(Class)), \+ memberchk(Class, [user, temporary])
    ->  refused(permission_error(module_property, class, temporary), 'Not a user module')
    ;   current_module(Module), current_predicate(Module:Name/Arity), own(Module, Name, Arity)
    ->  refused(permission_error(module_property, class, temporary), 'module is not empty')
    ;   set_module(Module:class(temporary)), b_setval('$temporary_module', Module)
    ).
refused(Formal, Message) :- throw(error(Formal, context(system:set_module/1, Message))).

/* An import ends where it is abolished, and the predicate stays in its own module. */
end(Module) :-
    forall(imported(Module, Name, Arity), abolish(Module:Name/Arity)),
    forall(( current_predicate(Module:Name/Arity), own(Module, Name, Arity) ), abolish(Module:Name/Arity)),
    findall(op(0, Type, Name), own_operator(Module, Type, Name), Operators),
    forall(member(op(Priority, Type, Name), Operators), op(Priority, Type, Module:Name)).

imported(Module, Name, Arity) :-
    predicate_property(Module:Head, imported_from(From)), From \== system, functor(Head, Name, Arity).
own_operator(Module, Type, Name) :-
    current_op(Priority, Type, Module:Name), \+ current_op(Priority, Type, user:Name).

own(Module, Name, Arity) :-
    functor(Head, Name, Arity), \+ predicate_property(Module:Head, imported_from(_)).
