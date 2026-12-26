/* Goals that may run at the same time. There is one thread here, and it runs them one after the other:
 * the answers are the same, but a goal that does not end keeps the ones after it from running. */
:- module(thread, [
    concurrent/3, concurrent_forall/2, concurrent_forall/3, concurrent_and/2, concurrent_and/3,
    concurrent_maplist/2, concurrent_maplist/3, concurrent_maplist/4, first_solution/3,
    call_in_thread/2, call_in_thread/3]).
:- autoload(library(apply), [maplist/2, maplist/3, maplist/4]).
:- autoload(library(error), [must_be/2, type_error/2]).
:- autoload(library(lists), [same_length/2]).
:- autoload(library(option), [option/3]).
:- meta_predicate
    concurrent(+, :, +), concurrent_forall(0, 0), concurrent_forall(0, 0, +), concurrent_and(0, 0),
    concurrent_and(0, 0, +), concurrent_maplist(1, +), concurrent_maplist(2, ?, ?),
    concurrent_maplist(3, ?, ?, ?), first_solution(-, :, +), call_in_thread(+, 0),
    call_in_thread(+, 0, :).

concurrent_and(Generate, Test) :- '$concurrent_and'(Generate, Test, []).
concurrent_and(Generate, Test, Options) :-
    '$concurrent_and'(Generate, Test, Options).
concurrent_forall(Generate, Test) :- concurrent_forall(Generate, Test, []).
concurrent_forall(Generate, Test, Options) :-
    \+ '$concurrent_and'(Generate, \+ call(Test), Options).

/* concurrent(+N, :Goals, +Options): each goal has one answer. */
concurrent(1, Module:Goals, _) :- !, all_once(Goals, Module).
concurrent(N, Module:Goals, Options) :-
    must_be(positive_integer, N), must_be(list(callable), Goals), must_be(list, Options),
    all_once(Goals, Module).
all_once([], _).
all_once([Goal|Goals], Module) :- once(Module:Goal), all_once(Goals, Module).

/* The lists may be open. Then they get at least two elements. */
concurrent_maplist(Goal, List) :-
    ( more_than_one(List) -> true ; true ), maplist(once_with(Goal), List).
concurrent_maplist(Goal, List1, List2) :-
    ( same_length(List1, List2), more_than_one(List1) -> true ; true ),
    maplist(once_with(Goal), List1, List2).
concurrent_maplist(Goal, List1, List2, List3) :-
    ( same_length(List1, List2), same_length(List2, List3), more_than_one(List1) -> true ; true ),
    maplist(once_with(Goal), List1, List2, List3).
more_than_one(List) :- length(List, Length), Length > 1.

once_with(Goal, X) :- call(Goal, X), !.
once_with(Goal, X, Y) :- call(Goal, X, Y), !.
once_with(Goal, X, Y, Z) :- call(Goal, X, Y, Z), !.

/* first_solution(-X, :Goals, +Options): X as the first goal leaves it that has an answer. Variables
 * that are not in X are not bound. A goal that fails or raises an error ends the search, unless on_fail
 * or on_error say that it is to continue. */
first_solution(X, Module:Goals, Options) :-
    must_be(list, Goals),
    option(on_fail(OnFail), Options, stop), option(on_error(OnError), Options, stop),
    first_answer(Goals, X, Module, OnFail, OnError, Answer), X = Answer.
first_answer([Goal|Goals], X, Module, OnFail, OnError, Answer) :-
    catch(findall(X, once(Module:Goal), Answers), Error, true),
    (   nonvar(Error)
    ->  (   OnError == stop -> throw(Error)
        ;   OnError == continue, first_answer(Goals, X, Module, OnFail, OnError, Answer)
        )
    ;   Answers = [Answer0] -> Answer = Answer0
    ;   OnFail == continue, first_answer(Goals, X, Module, OnFail, OnError, Answer)
    ).

/* call_in_thread(+Thread, :Goal): the only thread is main, whose number is 1. */
call_in_thread(Thread, Goal) :- call_in_thread(Thread, Goal, []).
call_in_thread(Thread, Goal, _) :-
    (   ( Thread == main ; Thread == 1 ) -> once(Goal)
    ;   var(Thread) -> throw(error(instantiation_error, _))
    ;   ( atom(Thread) ; integer(Thread) )
    ->  throw(error(existence_error(thread, Thread), context(system:thread_signal/2, _)))
    ;   throw(error(type_error(thread, Thread), context(system:thread_signal/2, _)))
    ).
