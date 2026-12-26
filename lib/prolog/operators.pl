/* Operators for a part of a file: what was declared is taken back afterwards. */
:- module(prolog_operator, [
    push_operators/1, push_operators/2, push_op/3, pop_operators/0, pop_operators/1]).
:- meta_predicate push_operators(:), push_operators(:, -), push_op(+, +, :), pop_operators(:).

/* What is to be taken back, the last first. A mark stands below the operators of push_operators/1. */
:- dynamic pushed/1.

/* push_operators(:Operators): op(Priority, Type, Name) for each of a list, until pop_operators/0. */
push_operators(Operators) :-
    push_operators(Operators, Before), asserta(pushed(mark)), asserta(pushed(Before)).

/* push_op(+Priority, +Type, :Name): one more of those that the next pop_operators/0 takes back. */
push_op(Priority, Type, Name) :-
    push_operators([op(Priority, Type, Name)], Before), asserta(pushed(Before)).

pop_operators :-
    retract(pushed(Before)), ( Before == mark -> true ; pop_operators(Before), fail ), !.

/* The same with what was BEFORE in the hands of the caller. */
push_operators(Module:Operators, Before) :-
    before(Operators, Module, Before), declare(Operators, Module).
pop_operators(Module:Before) :-
    ( Before = op(_, _, _) -> declare([Before], Module) ; declare(Before, Module) ).

before([], _, []).
before([op(_, Type, Name0)|Operators], Module, [op(Priority1, Type1, Name)|Before]) :-
    qualified(Name0, Module, Name),
    (   nonvar(Type), current_op(Priority0, Type0, Name), same_place(Type0, Type)
    ->  Priority1 = Priority0, Type1 = Type0
    ;   Priority1 = 0, Type1 = Type
    ),
    before(Operators, Module, Before).

/* A name has at most one operator before, one between and one behind its arguments. */
same_place(Type0, Type) :- place(Type0, Place), place(Type, Place).
place(fx, before).
place(fy, before).
place(xf, behind).
place(yf, behind).
place(xfx, between).
place(xfy, between).
place(yfx, between).

declare([], _).
declare([op(Priority, Type, Name0)|Operators], Module) :-
    qualified(Name0, Module, Name), op(Priority, Type, Name), declare(Operators, Module).

qualified(Name, Module, Module:Name) :- var(Name), !.
qualified(Module:Name0, _, Name) :- !, qualified(Name0, Module, Name).
qualified(Name, Module, Module:Name).
