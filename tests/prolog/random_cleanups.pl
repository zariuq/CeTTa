% What a cleanup sees of the calls in programs made by chance: each goal with its answers, and [c] where
% its cleanup comes among them. It comes before the last answer if the goal has left no alternative. The
% program is run as a text that is loaded and as clauses that are added. What is printed must not depend
% on whether the system compiles the calls: compiled_calls.py compares that.
%
% With two numbers after -- it takes the programs with these numbers and those between them.
:- use_module(random_programs).
:- use_module(function_programs).
:- use_module(library(lists)).

prepared.

seen(Goal, Shown, Text) :- text(cleaned(Goal), Shown, Text).
cleaned(Goal) :- call_cleanup(Goal, write('[c] ')).

show(Seed) :-
    program(Seed, Clauses, Goals), loaded(Seed, Clauses, L), asserted(Seed, Clauses, D), rules(Clauses),
    forall(nth1(I, Goals, Goal),
           (   nb_setval(calls, 200), text(random_programs:solve(Goal), Goal, _), nb_getval(calls, Left),
               (   Left == 0 -> true
               ;   seen(L:Goal, Goal, T1), seen(D:Goal, Goal, T2), format("~w ~w: ~w | ~w~n", [Seed, I, T1, T2])
               )
           )).

:- initialization(( numbers(1, 40, From, To), forall(between(From, To, Seed), show(Seed)), halt )).
