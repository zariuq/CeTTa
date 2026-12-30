/* Functions in arithmetic that are predicates of the program. */
:- module(arithmetic, [arithmetic_function/1, arithmetic_expression_value/2]).
:- autoload(library(error), [type_error/2]).
:- meta_predicate arithmetic_function(:), arithmetic_expression_value(:, -).

/* function(Head, Module): the predicate of Module with one argument more has the value of Head. */
:- multifile function/2.
:- dynamic function/2.
:- multifile system:term_expansion/2, system:goal_expansion/2.
:- dynamic system:term_expansion/2, system:goal_expansion/2.

/* :- arithmetic_function(+Name/Arity). */
arithmetic_function(Function) :-
    throw(error(context_error(nodirective, arithmetic_function(Function)), _)).

system:term_expansion((:- arithmetic_function(Function)), Clauses) :-
    prolog_load_context(module, Module), arithmetic:declared(Function, Module, Clauses).

declared(Function0, Module0, Clauses) :-
    Clauses = [(:- multifile(arithmetic:function/2)), arithmetic:function(Head, Module)],
    strip_module(Module0:Function0, Module, Function),
    (   subsumes_term(_/_, Function) -> Function = Name/Arity, functor(Head, Name, Arity)
    ;   type_error(predicate_indicator, Function)
    ).

/* A function is seen in its module, in those that import the predicate and in those below them. */
seen(Head, Module) :-
    function(Head, Home), functor(Head, Name, Arity0), Arity is Arity0+1, functor(Goal, Name, Arity),
    from(Module, Goal, Home), !.
from(Home, _, Home) :- !.
from(Module, Goal, Home) :- predicate_property(Module:Goal, imported_from(Home)), !.
from(Module, Goal, Home) :- import_module(Module, Above), from(Above, Goal, Home).

/* ----- Goals of the program that is read ----- */

/* X is mid(2*Y, 3)+1 becomes A is 2*Y, mid(A, 3, B), X is B+1. */
system:goal_expansion(X is Y, Goal) :- arithmetic:translated(X is Y, Goal).
system:goal_expansion(X =:= Y, Goal) :- arithmetic:translated(X =:= Y, Goal).
system:goal_expansion(X =\= Y, Goal) :- arithmetic:translated(X =\= Y, Goal).
system:goal_expansion(X < Y, Goal) :- arithmetic:translated(X < Y, Goal).
system:goal_expansion(X > Y, Goal) :- arithmetic:translated(X > Y, Goal).
system:goal_expansion(X =< Y, Goal) :- arithmetic:translated(X =< Y, Goal).
system:goal_expansion(X >= Y, Goal) :- arithmetic:translated(X >= Y, Goal).

translated(X is Expression, Goal) :- !,
    prolog_load_context(module, Module), without(Expression, Module, Value, Goals, Last),
    Goals \== Last,
    (   var(X), ends_in(Goals, Last, Value, X) -> Last = [], conjunction(Goals, Goal)
    ;   Last = [X is Value], conjunction(Goals, Goal)
    ).
translated(Comparison, Goal) :-
    Comparison =.. [Name, X, Y], prolog_load_context(module, Module),
    without(X, Module, X1, Goals, Goals1), without(Y, Module, Y1, Goals1, Last), Goals \== Last,
    Comparison1 =.. [Name, X1, Y1], Last = [Comparison1], conjunction(Goals, Goal).

/* The value is that of the last goal: X stands in its place. */
ends_in([_|Goals], Last, Value, X) :- Goals \== Last, !, ends_in(Goals, Last, Value, X).
ends_in(_, _, Value, X) :- var(Value), Value = X.

conjunction([Goal], Goal) :- !.
conjunction([Goal|Goals], (Goal, More)) :- conjunction(Goals, More).

/* without(+Expression, +Module, -Rest, -Goals, ?End): Rest has variables where Expression has functions
 * of the program, and Goals up to End give them their values. */
without(Expression, _, Expression, Goals, Goals) :- as_it_is(Expression), !.
without(Expression, Module, Rest, Goals, End) :-
    current_arithmetic_function(Expression), !,
    Expression =.. [Name|Arguments0], numeric(Name, Arguments0, Module, Arguments, Goals, End),
    Rest =.. [Name|Arguments].
without(Expression, Module, Value, Goals, End) :-
    callable(Expression), seen(Expression, Module), !,
    Expression =.. [Name|Arguments0],
    arguments(Arguments0, Module, Value, Arguments, Goals, [Goal|End]), Goal =.. [Name|Arguments].
without(Expression, _, _, _, _) :- type_error(evaluable, Expression).

as_it_is(Expression) :- var(Expression), !.
as_it_is(Expression) :- number(Expression), !.
as_it_is(Expression) :- string(Expression), !, string_length(Expression, 1).
as_it_is([_|Rest]) :- !, ( var(Rest) -> true ; Rest == [] ).
/* A value that is taken from a dict is asked for before the goal. */
as_it_is(Expression) :- compound(Expression), functor(Expression, '.', 2).

numeric(roundtoward, [Expression, How], Module, [Rest, How], Goals, End) :- !,
    without(Expression, Module, Rest, Goals, End).
numeric(_, Expressions, Module, Rests, Goals, End) :-
    each_without(Expressions, Module, Rests, Goals, End).
each_without([], _, [], End, End).
each_without([Expression|Expressions], Module, [Rest|Rests], Goals, End) :-
    without(Expression, Module, Rest, Goals, Goals1),
    each_without(Expressions, Module, Rests, Goals1, End).

/* The arguments of a predicate have to be values. */
arguments([], _, Value, [Value], End, End).
arguments([Expression|Expressions], Module, Value, [Argument|Arguments], Goals, End) :-
    without(Expression, Module, Rest, Goals, Goals1),
    ( as_it_is(Rest) -> Argument = Rest, Goals1 = Goals2 ; Goals1 = [Argument is Rest|Goals2] ),
    arguments(Expressions, Module, Value, Arguments, Goals2, End).

/* ----- At run time ----- */

/* arithmetic_expression_value(:Expression, -Value). A function of the program gets its arguments as
 * they are written. */
arithmetic_expression_value(Module:Expression, Value) :- value(Expression, Module, Value).

value(Expression, _, Value) :- var(Expression), !, Value is Expression.
value(Expression, _, Value) :- number(Expression), !, Value = Expression.
value(Expression, Module, Value) :-
    callable(Expression), seen(Expression, Module), !, call(Module:Expression, Value).
value(Expression, Module, Value) :-
    callable(Expression), current_arithmetic_function(Expression),
    Expression =.. [Name|Arguments0], values(Name, Arguments0, Module, Arguments),
    Expression1 =.. [Name|Arguments], Value is Expression1.
values(roundtoward, [Expression, How], Module, [Value, How]) :- !, value(Expression, Module, Value).
values(_, Expressions, Module, Values) :- values(Expressions, Module, Values).
values([], _, []).
values([Expression|Expressions], Module, [Value|Values]) :-
    value(Expression, Module, Value), values(Expressions, Module, Values).
