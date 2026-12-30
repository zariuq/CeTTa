/* Wrapped predicates. A call of the predicate runs the body of its outermost
 * wrapper. The closure in a body leads to the wrapper under it, and in the end
 * to the predicate's own clauses. */
:- module(system_wrapping,
          ['$wrap_predicate'/5, '$wrapped_predicate'/2, '$wrapped_implementation'/3,
           unwrap_predicate/2]).
:- autoload(library(error), [domain_error/2]).
:- autoload(library(lists), [append/3, member/2]).

:- meta_predicate
    '$wrap_predicate'(:, +, ?, ?, :),
    '$wrapped_predicate'(:, ?),
    '$wrapped_implementation'(:, +, ?),
    unwrap_predicate(:, ?).

:- dynamic
    layers/2,       % Predicate, [layer(Wrapper, Clause), ...] from the outside in
    closure/5.      % Predicate, Wrapper, Closure, Under, Clause

% '$wrap_predicate'(:Head, +Wrapper, -Closure, -Wrapped, :Body)
'$wrap_predicate'(Qualified, Wrapper, Closure, call(Under), Body) :-
    split(Qualified, Module, Head),
    compound_or_atom(Head, Name, Args),
    (   is_most_general_term(Head) -> true ; domain_error(most_general_term, Head)   ),
    length(Args, Arity), Predicate = Module:Name/Arity,
    wrapper_name(Wrapper), body(Body),
    own(Predicate),
    format(atom(Closure), '<closure>(~q,~q)', [Predicate, Wrapper]),
    goal(Closure, Args, Under),
    (   acyclic_term(Head-Body) -> true ; refuse(representation_error(cyclic_term))   ),
    term_to_atom('$wrap'(Name, Wrapper), Own),
    goal(Own, Args, OwnHead),
    wrapped(Predicate, Layers),
    transaction(add_layer(Layers, Predicate, Wrapper, Closure, (OwnHead :- Body))).

add_layer(Layers, Predicate, Wrapper, Closure, Rule) :-
    Predicate = Module:_,
    assertz(Module:Rule, Clause),
    (   append(Above, [layer(Wrapper, Old)|Below], Layers)
    ->  append(Above, [layer(Wrapper, Clause)|Below], New),
        erase(Old)
    ;   (   Layers = [layer(Next, _)|_] -> Lower = wrapper(Next) ; Lower = clauses   ),
        lead(Predicate, Wrapper, Closure, Lower),
        New = [layer(Wrapper, Clause)|Layers]
    ),
    put_layers(Predicate, New).

% A module that is still unknown is the one of the context.
split(Qualified, Module, Plain) :-
    strip_module(Qualified, Module0, Plain0),
    (   nonvar(Plain0), Plain0 = Module1:Plain1
    ->  (   var(Module1) -> Module1 = Module0, split(Module0:Plain1, Module, Plain)
        ;   refuse(type_error(module, Module1))
        )
    ;   Module = Module0, Plain = Plain0
    ).

compound_or_atom(Head, Name, Args) :-
    (   atom(Head) -> Name = Head, Args = []
    ;   compound_name_arguments(Head, Name, Args)
    ).

goal(Name, Args, Goal) :-
    (   Args == [] -> Goal = Name ; compound_name_arguments(Goal, Name, Args)   ).

wrapper_name(Wrapper) :-
    (   var(Wrapper) -> refuse(instantiation_error)
    ;   ( atom(Wrapper) ; Wrapper == [] ) -> true
    ;   refuse(type_error(atom, Wrapper))
    ).

% A goal that is still unknown inside a control structure is refused, too.
body(Body) :-
    split(Body, _, Plain),
    (   var(Plain) -> refuse(instantiation_error)
    ;   goals(Plain) -> true
    ;   refuse(type_error(callable, Plain))
    ).

goals(Goal) :- var(Goal), !, fail.
goals((A, B)) :- !, goals(A), goals(B).
goals((A ; B)) :- !, goals(A), goals(B).
goals((A -> B)) :- !, goals(A), goals(B).
goals((A *-> B)) :- !, goals(A), goals(B).
goals(\+ A) :- !, goals(A).
goals(_:A) :- !, goals(A).
goals(Goal) :- callable(Goal).

own(Module:Name/Arity) :-
    '$home_module'(Module, Name, Arity, Home),
    (   Home == Module
    ->  (   functor(Head, Name, Arity), promised(Module, Head)
        ->  ( Module == user -> PI = Name/Arity ; PI = Module:Name/Arity ),
            refuse(permission_error(redefine, imported_procedure, PI))
        ;   true
        )
    ;   module_property(Home, class(system)) -> refuse(permission_error(modify, static_procedure, Name/Arity))
    ;   Module \== user, '$home_module'(user, Name, Arity, Home) -> true
    ;   refuse(permission_error(redefine, imported_procedure, Home:Name/Arity))
    ).

% By autoload/2: it will be the predicate of the library.
promised(Module, Head) :-
    '$c_current_predicate'(_, Module:Head), '$get_predicate_attribute'(Module:Head, defined, 0),
    \+ '$get_predicate_attribute'(Module:Head, exported, 1).

refuse(Error) :- refuse(Error, '$c_wrap_predicate'/5).
refuse(Error, Predicate) :- throw(error(Error, context(system:Predicate, _))).

/* The layers are gone when the predicate has been defined anew by another
 * file: then its calls are no longer led to a wrapper. */
wrapped(Predicate, Layers) :-
    (   layers(Predicate, Layers0)
    ->  '$redirect'(Predicate, Own, Own),
        (   Own == [] -> retractall(layers(Predicate, _)), Layers = []
        ;   Layers = Layers0
        )
    ;   Layers = []
    ).

/* A call goes to the first of the layers. This is the last step of a transaction:
 * if the engine cannot do it nothing has changed. */
put_layers(Predicate, Layers) :-
    retractall(layers(Predicate, _)),
    (   Layers = [layer(First, _)|_]
    ->  assertz(layers(Predicate, Layers)),
        findall(Wrapper, member(layer(Wrapper, _), Layers), Wrappers),
        Predicate = _:Name/_, term_to_atom('$wrap'(Name, First), Own), New = Own-Wrappers
    ;   New = []
    ),
    '$redirect'(Predicate, _, New).

/* Where a closure leads. A program may have kept the closure of a wrapper that
 * has been taken away: it still leads to what was under it. */
lead(Predicate, Wrapper, Closure, Lower) :-
    Predicate = Module:Name/Arity,
    length(Args, Arity), goal(Closure, Args, Head),
    (   Lower = wrapper(Next)
    ->  term_to_atom('$wrap'(Name, Next), Own), goal(Own, Args, Goal0), Goal = Module:Goal0
    ;   goal(Name, Args, Goal0), Goal = '$own_clauses'(Module:Goal0)
    ),
    forall(retract(closure(Predicate, Wrapper, _, _, Old)), erase(Old)),
    assertz(system:(Head :- Goal), Clause),
    assertz(closure(Predicate, Wrapper, Closure, Lower, Clause)).

unwrap_predicate(Qualified, Wrapper) :-
    '$indicated'(Qualified, Module, Name, Arity, unwrap_predicate/2),
    Predicate = Module:Name/Arity,
    wrapped(Predicate, Layers),
    append(Above, [layer(Wrapper, Clause)|Below], Layers),
    !,
    append(Above, Below, New),
    transaction(( closure(Predicate, Wrapper, _, Lower, _),
                  forall(closure(Predicate, Upper, Closure, wrapper(Wrapper), _),
                         lead(Predicate, Upper, Closure, Lower)),
                  erase(Clause), put_layers(Predicate, New) )).

% '$wrapped_predicate'(:Head, -Wrappers): Name-Clause from the outside in.
'$wrapped_predicate'(Qualified, Wrappers) :-
    predicate(Qualified, Predicate, _, '$wrapped_predicate'/2),
    wrapped(Predicate, Layers), Layers \== [],
    findall(Wrapper-Clause, member(layer(Wrapper, Clause), Layers), Wrappers).

% '$wrapped_implementation'(:Goal, +Wrapper, -Under): what that wrapper wraps.
'$wrapped_implementation'(Qualified, Wrapper, Under) :-
    predicate(Qualified, Predicate, Args, '$wrapped_implementation'/3),
    (   var(Wrapper) -> refuse(instantiation_error, '$wrapped_implementation'/3)
    ;   ( atom(Wrapper) ; Wrapper == [] ) -> true
    ;   refuse(type_error(atom, Wrapper), '$wrapped_implementation'/3)
    ),
    wrapped(Predicate, Layers),
    (   memberchk(layer(Wrapper, _), Layers)
    ->  closure(Predicate, Wrapper, Closure, _, _),
        goal(Closure, Args, Goal), Under = Goal
    ;   Wrapper == (table),
        '$table_descriptor'(Qualified, Handle, _),
        Under = '$table_clauses'(Handle,Qualified)
    ).

predicate(Qualified, Module:Name/Arity, Args, Predicate) :-
    strip_module(Qualified, Module, Head),
    (   var(Head) -> refuse(instantiation_error, Predicate)
    ;   callable(Head) -> compound_or_atom(Head, Name, Args), length(Args, Arity)
    ;   refuse(type_error(callable, Head), Predicate)
    ).
