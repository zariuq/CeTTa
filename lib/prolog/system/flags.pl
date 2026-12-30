/* Prolog flags that are set for a while, and the keys of flag/3. */
:- module(system_flags, [push_prolog_flag/2, pop_prolog_flag/1, current_flag/1, '$flag_mask'/4,
                         prolog_stack_property/2, set_prolog_stack/2]).
:- meta_predicate push_prolog_flag(:, +), pop_prolog_flag(:).
:- meta_predicate '$flag_mask'(3,+,+,-).

% Parameters are enumerated by key, then by area. Asking about one
% particular key must not also observe the legacy limit parameter.
stack(local).
stack(global).
stack(trail).
parameter(limit).
parameter(spare).
parameter(min_free).
parameter(low).
parameter(factor).

prolog_stack_property(Stack, Property) :-
    ( var(Property) -> true ; compound(Property), functor(Property, Key, 1) ),
    parameter(Key), stack(Stack),
    stack_notice(Key, Stack),
    '$stack_parameter'(Stack, Key, Value),
    Property =.. [Key,Value].

set_prolog_stack(Stack, Property) :-
    ( var(Property) -> wrong(instantiation_error, set_prolog_stack/2) ; true ),
    compound(Property), functor(Property, Key, 1), arg(1, Property, Expression),
    catch((Value is Expression, '$set_stack_parameter'(Stack, Key, Value)),
          error(Formal,_), wrong(Formal, set_prolog_stack/2)),
    stack_notice(Key, Stack).

:- dynamic seen_limit/1.
stack_notice(limit, Stack) :- !,
    ( seen_limit(Stack) -> true
    ; assertz(seen_limit(Stack)), print_message(warning, deprecated(set_prolog_stack(Stack,limit)))
    ).
stack_notice(_, _).

:- multifile prolog:message//1.
prolog:message(deprecated(set_prolog_stack(_,limit))) -->
    ['set_prolog_stack/2: limit(Size) sets the combined limit.', nl,
     'See https://www.swi-prolog.org/changes/stack-limit.html'].

% Compute a tentative value first. Only the caller publishes a completed
% adjustment. A disabled test fails normally, including inside a list.
'$flag_mask'(Bit,Spec,A,B) :-
    ( acyclic_term(Spec) -> change(Bit,Spec,A,B) ; malformed(Spec) ).

change(Bit,Spec,A,B) :-
    ( var(Spec) -> throw(error(instantiation_error,_))
    ; Spec == [] -> B=A
    ; Spec = [H|T] -> change(Bit,H,A,M), change(Bit,T,M,B)
    ; Spec = +(Name) -> call(Bit,set,Name,N), B is A \/ N
    ; Spec = -(Name) -> call(Bit,clear,Name,N), B is A /\ \ N
    ; Spec = ?(Name) -> call(Bit,test,Name,N), A /\ N =\= 0, B=A
    ; malformed(Spec)
    ).

malformed(Spec) :- throw(error(type_error('+|-|?(Flag)',Spec),_)).

/* pushed(Flag, Before): value(Value) that the flag had before, or none if there
 * was no such flag. The last one that was pushed comes first. */
:- thread_local pushed/2.

push_prolog_flag(Key, Value) :-
    flag_named(Key, push_prolog_flag/2, Flag),
    (   current_prolog_flag(Flag, Old) -> Before = value(Old) ; Before = none   ),
    catch(transaction(( asserta(pushed(Flag, Before)), '$push_flag'(Flag, Value) )),
          error(Formal, _), wrong(Formal, push_prolog_flag/2)).

pop_prolog_flag(Key) :-
    flag_named(Key, pop_prolog_flag/1, Flag),
    (   clause(pushed(Flag, Before), true, Pushed) -> true
    ;   wrong(existence_error(pushed_flag, Flag), pop_prolog_flag/1)
    ),
    (   Before = value(Old) -> set_prolog_flag(Flag, Old) ; '$remove_flag'(Flag)   ),
    erase(Pushed).

/* The syntax of a text belongs to its module. */
flag_named(Key, Predicate, Flag) :-
    strip_module(Key, Module, Name),
    (   var(Name) -> wrong(instantiation_error, Predicate)
    ;   \+ atom(Name) -> wrong(type_error(atom, Name), Predicate)
    ;   memberchk(Name, [double_quotes, back_quotes, character_escapes, rational_syntax, var_prefix]),
        Module \== user, \+ '$current_source_module'(Module)
    ->  Flag = Module:Name
    ;   Flag = Name
    ).

current_flag(Key) :-
    (   var(Key) -> '$current_flag'(Key)
    ;   compound(Key) -> functor(Key, Name, Arity), functor(General, Name, Arity), known(General)
    ;   ( atom(Key) ; Key == [] ; integer(Key), abs(Key) < 1<<63 ) -> known(Key)
    ;   wrong(type_error(key, Key), current_flag/1)
    ).
known(Key) :- '$current_flag'(Key0), Key0 =@= Key, !.

wrong(Formal, Predicate) :- throw(error(Formal, context(system:Predicate, _))).
