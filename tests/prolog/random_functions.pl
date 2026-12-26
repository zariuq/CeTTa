% Whatever way a call finds its answer, it is the same answer: for programs of functions made by chance,
% as random_programs.pl runs them.
%
% With two numbers after -- it takes the programs with these numbers and those between them.
:- use_module(laws).
:- use_module(random_programs).
:- use_module(function_programs).

prepared.

differing(From, To, Seed, Goal, Texts) :-
    numbers(From, To, A, B), between(A, B, Seed),
    program(Seed, Clauses, Goals), different(200, Seed, Clauses, Goals, Goal, Texts).

law(differing(1, 60, Seed, Goal, Texts), Seed-Goal-Texts, []).
law(( numbers(0, 1, From, _), From == 0, differing(100140, 100170, Seed, Goal, Texts) ), Seed-Goal-Texts, []).

:- initialization(( check_laws(random_functions), halt )).
