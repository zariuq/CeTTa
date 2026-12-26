% Whatever way a program runs, it gives the same answers. For small programs made by chance: each runs
% as a text that is loaded, as clauses that are added one by one, and through the interpreter below,
% which follows the definition of each control construct. The answers in their order, what is written on
% the way and the error that ends a run must be the same.
:- module(random_programs, [different/6, rules/1, first_answer/2, numbers/4, m/1, turn/1, turn/0,
                            joined/2, chance/1, below/2, one_of/2, some/4,
                            text/3, loaded/3, asserted/3]).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- meta_predicate some(+, +, 1, -), text(0, ?, -).
:- dynamic(rule/2).

% The interpreter. body(Goal, End) has an answer for each way through Goal: End is `done`, or
% `cut(Rest)` where a cut was met and Rest is still to do. Nothing before the cut is tried again then.
% The predicates of a program have names such as p_1.
solve(Goal) :-
    limited(Goal), rule(Goal, Body), body(Body, End),
    ( End = cut(Rest), !, resume(Rest) ; End == done ), limited(Goal).

resume(Goal) :- body(Goal, End), ( End = cut(Rest), !, resume(Rest) ; End == done ).

body(Goal, _) :- var(Goal), !, throw(error(instantiation_error, _)).
body(!, End) :- !, End = cut(true).
body((A, B), End) :- !, body(A, End0), ( End0 = cut(Rest) -> End = cut((Rest, B)) ; body(B, End) ).
body((C -> A ; B), End) :- !, ( resume(C) -> body(A, End) ; body(B, End) ).
body((C *-> A ; B), End) :- !, ( resume(C) *-> body(A, End) ; body(B, End) ).
body((A ; B), End) :- !, ( body(A, End) ; body(B, End) ).
body((C -> A), End) :- !, ( resume(C) -> body(A, End) ).
body((C *-> A), End) :- !, resume(C), body(A, End).
body(Goal, done) :- goal(Goal).

goal(\+ A) :- !, \+ resume(A).
goal(call(A)) :- !, resume(A).
goal(once(A)) :- !, ( resume(A) -> true ).
goal(ignore(A)) :- !, ( resume(A) -> true ; true ).
goal(forall(A, B)) :- !, \+ ( resume(A), \+ resume(B) ).
goal(call(A, X)) :- !, with(A, X, B), resume(B).
goal(maplist(A, Xs)) :- !, each(Xs, A).
goal(findall(T, A, L)) :- !, findall(T, resume(A), L).
goal(aggregate_all(count, A, N)) :- !, fold(resume(A), 1, sum, 0, N).
goal(aggregate_all(sum(E), A, N)) :- !, fold(resume(A), E, sum, 0, N).
goal(aggregate_all(max(E), A, N)) :- !, fold(resume(A), E, max, none, N), N \== none.
goal(catch(A, Ball, B)) :- !, catch(resume(A), Ball, resume(B)).
goal(turn(A)) :- !, turn, small(A), solve(A).
goal(X is E) :- !, limited(E), Y is E, limited(Y), X = Y.
goal(A) :- functor(A, Name, _), sub_atom(Name, 1, 1, 1, '_'), !, solve(A).
goal(A) :- limited(A), ( ordered(A, X, Y), by_age(X, Y) -> beyond ; call(user:A) ).

% The order of two variables without a value is no property of a program: another way of running it may
% create them in another order.
ordered(X @< Y, X, Y).
ordered(X @>= Y, X, Y).
by_age(X, Y) :-
    X \== Y,
    (   var(X) -> var(Y)
    ;   compound(X), compound(Y), functor(X, F, N), functor(Y, F, N),
        between(1, N, I), arg(I, X, A), arg(I, Y, B), A \== B, !, by_age(A, B)
    ).

with(A, X, B) :- A =.. As, append(As, [X], Bs), B =.. Bs.

each([], _).
each([X|Xs], A) :- with(A, X, B), resume(B), each(Xs, A).

% The value so far is kept in a global variable of this fold.
fold(Goal, E, How, Start, Result) :-
    nb_getval(folds, N0), N is N0+1, nb_setval(folds, N),
    atom_concat(fold_, N, Key), nb_setval(Key, Start),
    (   call(Goal), nb_getval(Key, S0), step(How, E, S0, S), nb_setval(Key, S), fail
    ;   nb_getval(Key, Result0)
    ),
    Result = Result0.

step(sum, E, S0, S) :- S is S0+E.
step(max, E, S0, S) :- X is E, ( S0 == none -> S = X ; S is max(S0, X) ).

% Where a program may be endless, the interpreter takes only so many steps, and none with a large term
% or a very large number. What needs more is not run in the other ways.
limited(Goal) :-
    nb_getval(calls, N),
    (   N == unlimited -> true
    ;   N > 0, within(Goal, 400, _) -> N1 is N-1, nb_setval(calls, N1)
    ;   beyond
    ).
beyond :- nb_setval(calls, 0), throw(enough).

% What the programs call: a mark, and a turn, of which a run has only so many. The goal of a turn has
% a limit, and so has the number of facts, so that no program grows for ever.
m(X) :- shown(m(X)).

:- meta_predicate turn(0).
turn(M:Goal) :- turn, small(Goal), call(M:Goal).
turn :-
    nb_getval(turns, N),
    ( N > 0, predicate_property(user:d(_), number_of_clauses(F)), F < 40 -> true ; throw(enough) ),
    N1 is N-1, nb_setval(turns, N1).

small(T) :- ( within(T, 100, _) -> true ; throw(large) ).
within(T, N0, N) :-
    N0 > 0, N1 is N0-1,
    (   compound(T) -> functor(T, _, A), parts_within(A, T, N1, N)
    ;   number(T), rational(T, A, B), max(abs(A), B) > 1<<2000 -> fail
    ;   N = N1
    ).
parts_within(0, _, N, N) :- !.
parts_within(I, T, N0, N) :- arg(I, T, A), within(A, N0, N1), J is I-1, parts_within(J, T, N1, N).

shown(X) :- \+ within(X, 500, _), !, write('large ').
shown(X) :- \+ \+ ( copy_term(X, Y, _), numbervars(Y, 0, _), print(Y), write(' ') ).

% The text of one run: up to ten answers, and how it ends.
text(Goal, Shown, Text) :-
    ignore(user:prepared),
    nb_setval(turns, 200), nb_setval(answers, 10), nb_setval(folds, 0), nb_setval(global, 0),
    with_output_to(string(Text), \+ \+ run(Goal, Shown)).

run(Goal, Shown) :-
    catch(( call(Goal), shown(yes(Shown)), last_answer -> write(more) ; write(no) ), Ball, ended(Ball)).
last_answer :- nb_getval(answers, N), N1 is N-1, nb_setval(answers, N1), N1 =:= 0.

ended(error(Error, _)) :- !, shown(error(Error)).
ended(Ball) :- shown(ball(Ball)).

% The three ways: the interpreter's rules, a text, and clauses of a dynamic predicate.
rules(Clauses) :-
    retractall(rule(_, _)), forall(member((H :- B), Clauses), ( called(B, C), assertz(rule(H, C)) )).

% A variable that stands for a goal is a call of what it will be.
called(A, call(A)) :- var(A), !.
called((A, B), (C, D)) :- !, called(A, C), called(B, D).
called((A ; B), (C ; D)) :- !, called(A, C), called(B, D).
called((A -> B), (C -> D)) :- !, called(A, C), called(B, D).
called((A *-> B), (C *-> D)) :- !, called(A, C), called(B, D).
called(A, A).

% In SWI-Prolog a unification after the head of a loaded clause counts as part of the head, and goals
% that wait for one of its variables run after it, unless the flag optimise_unify is false.
loaded(Name, Clauses, M) :-
    atom_concat(loaded_, Name, M), Style = [-singleton, -no_effect],
    with_output_to(string(Text), (
        format(":- module(~q, []).~n:- style_check(~q).~n", [M, Style]),
        format(":- set_prolog_flag(optimise_unify, false).~n"),
        forall(member(C, Clauses),
               ( numbervars(C, 0, _), write_canonical_term(C), write('.\n') )))),
    setup_call_cleanup(open_string(Text, S), load_files(M, [stream(S), silent(true)]), close(S)).
write_canonical_term(C) :- write_term(C, [quoted(true), numbervars(true), ignore_ops(true)]).

asserted(Name, Clauses, M) :-
    atom_concat(asserted_, Name, M), forall(member(C, Clauses), assertz(M:C)).

% Goal is one of Goals whose three runs differ. The interpreter has a limit of Calls.
different(Calls, Name, Clauses, Goals, Goal, Texts) :-
    rules(Clauses), loaded(Name, Clauses, L), asserted(Name, Clauses, A),
    member(Goal, Goals),
    nb_setval(calls, Calls), text(solve(Goal), Goal, T1), nb_getval(calls, Left), Left \== 0,
    text(L:Goal, Goal, T2), text(A:Goal, Goal, T3),
    \+ ( T1 == T2, T1 == T3 ),
    Texts = [T1, T2, T3].

% The first answer of a goal of the present rules, if it has one that a clause can hold.
first_answer(Calls, Goal) :-
    nb_setval(calls, Calls), catch(with_output_to(string(_), solve(Goal)), _, fail), !,
    acyclic_term(Goal), term_attvars(Goal, []).

% Chance: always the same numbers for a program.
chance(Seed) :- S is Seed*7919+17, nb_setval(chance, S), below(2, _).
below(N, X) :-
    nb_getval(chance, S0), S is (S0*1103515245+12345) /\ 0x7fffffff, nb_setval(chance, S),
    X is (S >> 12) mod N.
one_of(Xs, X) :- length(Xs, N), below(N, I), nth0(I, Xs, X).
some(From, To, G, Gs) :- D is To-From+1, below(D, I), N is From+I, length(Gs, N), maplist(G, Gs).

joined([], true).
joined([G], G) :- !.
joined([G|Gs], (G, B)) :- joined(Gs, B).

% The numbers of the programs to run: two numbers after -- or those of the suite.
numbers(_, _, From, To) :-
    current_prolog_flag(argv, Argv), append(_, [A, B], Argv),
    atom_number(A, From), atom_number(B, To), !.
numbers(From, To, From, To).
