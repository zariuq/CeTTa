:- module(thread, [concurrent_and/2, concurrent_and/3, concurrent_forall/2, concurrent_forall/3]).
:- meta_predicate concurrent_and(0,0), concurrent_and(0,0,?),
                  concurrent_forall(0,0), concurrent_forall(0,0,?).

concurrent_and(Generate, Test) :- '$concurrent_and'(Generate, Test, []).
concurrent_and(Generate, Test, Options) :-
    '$concurrent_and'(Generate, Test, Options).
concurrent_forall(Generate, Test) :- concurrent_forall(Generate, Test, []).
concurrent_forall(Generate, Test, Options) :-
    \+ '$concurrent_and'(Generate, \+ call(Test), Options).
