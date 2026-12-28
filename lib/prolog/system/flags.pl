/* Prolog flags that are set for a while, and the keys of flag/3. */
:- module(system_flags, [push_prolog_flag/2, pop_prolog_flag/1, current_flag/1]).
:- meta_predicate push_prolog_flag(:, +), pop_prolog_flag(:).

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
    ;   ( atom(Key) ; Key == [] ; integer(Key) ) -> known(Key)
    ;   wrong(type_error(key, Key), current_flag/1)
    ).
known(Key) :- '$current_flag'(Key0), Key0 =@= Key, !.

wrong(Formal, Predicate) :- throw(error(Formal, context(system:Predicate, _))).
