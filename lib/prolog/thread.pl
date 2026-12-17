:- module(thread, [concurrent_and/2, concurrent_and/3, concurrent_forall/2, concurrent_forall/3]).
:- meta_predicate concurrent_and(0,0), concurrent_and(0,0,?),
                  concurrent_forall(0,0), concurrent_forall(0,0,?).

% A session currently has one execution worker. In this mode each
% generated binding is consumed before asking for the next one.
concurrent_and(Generate, Test) :- call(Generate), call(Test).
concurrent_and(Generate, Test, Options) :-
    worker_options(Options), concurrent_and(Generate, Test).
concurrent_forall(Generate, Test) :- forall(call(Generate), call(Test)).
concurrent_forall(Generate, Test, Options) :-
    worker_options(Options), concurrent_forall(Generate, Test).

worker_options([]).
worker_options([threads(N)|Rest]) :-
    must_be(integer, N),
    ( N =:= 1 -> worker_options(Rest) ; throw(error(resource_error(threads), _)) ).
