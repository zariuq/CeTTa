:- use_module(laws).
:- use_module(library(arithmetic)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Predicates of the program as functions in arithmetic. */

:- arithmetic_function(mid/2).
:- arithmetic_function(twice/1).
:- arithmetic_function(ten/0).
:- arithmetic_function(near/1).
:- arithmetic_function(sin/1).
mid(A, B, C) :- C is (A+B)/2.
twice(X, Y) :- Y is X*2.
ten(10).
near(X, X).
near(X, Y) :- Y is X+100.
sin(X, mysin(X)).

:- dynamic other/2.
:- module_transparent hidden/0.
hidden.

average(X, Y, M) :- M is mid(X, Y).
steps(X) :- X is mid(twice(1), ten)*2.
greater(X) :- twice(X) > ten, twice(X) =\= 2*ten.
choose(X, Y) :- ( X < twice(2) -> Y is -twice(X) ; Y is max(twice(X), 100) ).
answers(L) :- findall(X, ( member(Y, [1, 2]), X is near(Y)+near(10) ), L).
late(X) :- Y = twice(3), X is Y.

/* A module that has functions of its own. */
af1_text(":- module(af1, [half/2]).\n\c
:- arithmetic_function(half/1).\n\c
half(X, Y) :- Y is X/2.\n\c
:- arithmetic_function(own/0).\n\c
own(1).\n\c
a(X) :- X is half(4)+own.\n").
:- meta_predicate raised(0, -).
raised(Goal, Result) :-
    (   catch(Goal, error(Formal, _), true) -> ( nonvar(Formal) -> Result = Formal ; Result = yes )
    ;   Result = no
    ).
/* What programs do with them. */
law(( average(3, 5, A), steps(B), choose(1, C), choose(7, D), choose(70, E) ), [A, B, C, D, E],
    [[4, 12, -2, 100, 140]]).
law(( member(X, [5, 6, 10]), ( greater(X) -> R = yes ; R = no ) ), R, [no, yes, no]).
law(answers(L), L, [[11, 111, 111, 211, 12, 112, 112, 212]]).
law(( catch(late(_), error(E, _), true) ), E, [type_error(evaluable, twice/1)]).

/* What a goal becomes. The values of the arguments come first, and what needs no predicate stays. */
law(( member(G, [_ is mid(1, 2), _ is mid(1, 2)+1, _ is mid(twice(1), ten)*2, _ is twice(1+2),
     _ is twice(twice(_)), 1 is twice(_), twice(_) =< ten, 1+2 < 4, _ is _, _ is sin(0),
     _ is roundtoward(twice(1), to_nearest), _ is twice("a"), _ is twice([1]), _ is twice(pi),
     findall(X, X is twice(1), _), (_ is ten, \+ 1 < ten), _ = twice(1), succ(1, _)]),
     expand_goal(G, H) ), H,
    [mid(1, 2, _), (mid(1, 2, A), _ is A+1), (twice(1, B), ten(C), mid(B, C, D), _ is D*2),
     (E is 1+2, twice(E, _)), (twice(_, F), twice(F, _)), (twice(_, G), 1 is G),
     (twice(_, H), ten(I), H=<I), 1+2<4, _ is _, _ is sin(0),
     (twice(1, J), _ is roundtoward(J, to_nearest)), twice("a", _), twice([1], _),
     (K is pi, twice(K, _)), findall(L, twice(1, L), _), (ten(_), \+ (ten(M), 1<M)), _=twice(1),
     succ(1, _)]).
law(( member(G, [_ is no_such(1), _ is foo, _ is twice(foo), _ is twice(1)+f(_), 1 =:= foo, _ is [],
     _ is [1, 2], _ is user:twice(1), _ is mid(1)]), catch(expand_goal(G, _), error(E, _), true) ), E,
    [type_error(evaluable, no_such(1)), type_error(evaluable, foo), type_error(evaluable, foo),
     type_error(evaluable, f(_)), type_error(evaluable, foo), type_error(evaluable, []),
     type_error(evaluable, [1, 2]), type_error(evaluable, user:twice(1)),
     type_error(evaluable, mid(1))]).

/* At run time. */
law(( member(E, [1+2, twice(2)+1, ten, mid(1, ten), max(twice(1), 3), -twice(1), sin(0), cos(0), 1.5,
     near(1), near(1)+near(2), twice([1]), 2**0.5]),
     findall(V, arithmetic_expression_value(E, V), L) ), L, raises(type_error(evaluable, ten/0))).
law(( member(E, [foo, foo(1), ten+a, "a", [1], a:b, {}, max(foo, 1)]),
     ( arithmetic_expression_value(E, _) -> R = yes ; R = no ) ), R, [no, no, no, no, no, no, no, no]).
law(( member(E, [_, 1/0, twice(foo), mid(1, twice(3)), 1+_]),
     catch(arithmetic_expression_value(E, _), error(F, _), true) ), F,
    [instantiation_error, evaluation_error(zero_divisor), type_error(evaluable, foo/0),
     type_error(evaluable, twice/1), instantiation_error]).
law(( member(E-V, [1-2, 1-1, twice(1)-2, twice(1)-3, 1+1-2.0]),
     ( arithmetic_expression_value(E, V) -> R = yes ; R = no ) ), R, [no, yes, yes, no, no]).

/* The directive is one of a file, and a function is seen where the predicate is. */
law(( member(F, [foo/1, foo, _]), catch(arithmetic_function(F), error(E, _), true) ), E,
    [context_error(nodirective, arithmetic_function(user:foo/1)),
     context_error(nodirective, arithmetic_function(user:foo)),
     context_error(nodirective, arithmetic_function(user:_))]).
law(( af1_text(T), open_string(T, S), load_files(af1, [stream(S)]), af1:a(X),
     raised(expand_goal(_ is half(1), _), E), expand_goal(af1:(_ is half(1)), G),
     user:import(af1:half/2), expand_goal(_ is half(1), H),
     raised(expand_goal(_ is own, _), E2) ), [X, E, G, H, E2],
    [[3, yes, af1:half(1, _), half(1, _), type_error(evaluable, own)]]).

/* A hook that asks for the module of the text gets the one that stands before the goal. */
law(( assertz((goal_expansion(where, in(M)) :- prolog_load_context(module, M))), member(G, [where,
     h1:where, h1:(where, h2:where, where), (h1:where ; where), findall(x, h1:where, _),
     h1:findall(x, where, _), bagof(x, Y^h1:where, _)]), expand_goal(G, H) ), H,
    [in(user), h1:in(h1), h1:(in(h1), h2:in(h2), in(h1)), (h1:in(h1);in(user)),
     findall(x, h1:in(h1), _), h1:findall(x, in(h1), _), bagof(x, _^h1:in(user), _)]).

% A value that is taken from a dict is no function.
half_of(D, X) :- X is twice(D.a) / 4 + D.b.
law(( half_of(_{a:4, b:1}, X), Y is X ), Y, [3]).

:- initialization(( check_laws(arithmetic_functions), halt )).
