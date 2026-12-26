% law(Goal, Term, Answers) says what a goal gives in SWI-Prolog: the list of
% Term for each answer, up to the names of variables, or raises(Error) for the
% first argument of error/2, or throws(Ball). Cyclic answers are compared as =.
% Nothing here assigns arguments of terms or loads a library that does: a program
% that does so may run in another way.
:- module(laws, [check_laws/1]).

check_laws(What) :-
    findall(Goal-Found, (user:law(Goal, Term, Answers), broken(Goal, Term, Answers, Found)), Wrong),
    findall(x, clause(user:law(_, _, _), _), Laws), length(Laws, Count),
    (   Count =:= 0
    ->  format("FAIL: no laws of ~w~n", [What]),
        halt(1)
    ;   Wrong == []
    ->  format("PASS: ~d laws of ~w~n", [Count, What])
    ;   forall(member(Goal-Found, Wrong), format("FAIL: ~q~n      gives ~q~n", [Goal, Found])),
        halt(1)
    ).

broken(Goal, Term, Answers, Found) :-
    catch(( findall(Term, user:Goal, Found) ),
          Ball,
          ( nonvar(Ball), Ball = error(Error, _) -> Found = raises(Error) ; Found = throws(Ball) )),
    \+ alike(Found, Answers).

alike(Found, Answers) :- acyclic_term(Found), !, Found =@= Answers.
alike(Found, Found).
