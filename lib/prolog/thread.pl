/* Each concurrent conjunction and race borrows turns from its caller.
 * A race cuts the outstanding alternatives at its first terminal report. */
:- module(thread, [
    concurrent/3, concurrent_forall/2, concurrent_forall/3, concurrent_and/2, concurrent_and/3,
    concurrent_maplist/2, concurrent_maplist/3, concurrent_maplist/4, first_solution/3,
    call_in_thread/2, call_in_thread/3]).
:- autoload(library(apply), [maplist/2, maplist/3, maplist/4, maplist/5]).
:- autoload(library(error), [must_be/2, is_list_or_partial_list/1]).
:- autoload(library(lists), [same_length/2]).
:- autoload(library(option), [option/2, option/3, meta_options/3]).
:- meta_predicate
    concurrent(+, :, +), concurrent_forall(0, 0), concurrent_forall(0, 0, +), concurrent_and(0, 0),
    concurrent_and(0, 0, +), concurrent_maplist(1, +), concurrent_maplist(2, ?, ?),
    concurrent_maplist(3, ?, ?, ?), first_solution(-, :, +), call_in_thread(+, 0),
    call_in_thread(+, 0, :).

concurrent_and(Generate, Test) :- '$concurrent_and'(Generate, Test, []).
concurrent_and(Generate, Test, Options) :-
    threads(Options, Threads), '$concurrent_and'(Generate, Test, Threads).
concurrent_forall(Generate, Test) :- concurrent_forall(Generate, Test, []).
concurrent_forall(Generate, Test, Options) :-
    threads(Options, Threads), \+ '$concurrent_and'(Generate, \+ call(Test), Threads).

/* Other options are not looked at. */
threads(Options, Threads) :-
    ( option(threads(N), Options) -> Threads = [threads(N)] ; Threads = [] ).

/* Each job is a private copy. Publish all projections together,
 * after every job has succeeded. Early replies never instantiate
 * the caller's variables while it is still dispatching other jobs. */
concurrent(1, Module:Goals, _) :- !, all_once(Goals, Module).
concurrent(N, Module:Goals, Options) :-
    must_be(positive_integer, N), must_be(list(callable), Goals),
    length(Goals, Count),
    (   Count == 0 -> true
    ;   must_be(list, Options),
        Limit is min(N,Count),
        functor(Answers, results, Count),
        setup_call_cleanup(message_queue_create(Q),
            workers(Limit, Options, Q, [], Module, Goals, Answers, Bindings),
            message_queue_destroy(Q)),
        maplist(publish, Bindings)
    ).

all_once([], _).
all_once([Goal|Goals], Module) :- once(Module:Goal), all_once(Goals, Module).

/* The group owns its children until join. */
workers(0, _, Q, Free, Module, Goals, Answers, Bindings) :- !,
    length(Free, Count),
    schedule(Goals, Module, 1, Q, Free, Answers, Bindings),
    collect(Count, Q, Answers).
workers(N, Options, Q, Free, Module, Goals, Answers, Bindings) :-
    Next is N-1,
    setup_call_cleanup(thread_create(serve(Q), T, Options),
        workers(Next, Options, Q, [T|Free], Module, Goals, Answers, Bindings),
        close_worker(T)).

close_worker(T) :-
    catch(thread_signal(T, thread_exit(closed)), error(existence_error(thread,_),_), true),
    thread_join(T, _).

serve(Q) :-
    thread_self(Self),
    setup_call_cleanup(true, serve(Q, Self), thread_send_message(Q, stopped(Self))).
serve(Q, Self) :-
    thread_get_message(job(I, Goal, Vars)),
    catch(( call(Goal) -> Reply = done(Self,I,Vars) ; Reply = failed ), E, Reply = thrown(E)),
    thread_send_message(Q, Reply),
    serve(Q, Self).

/* A reply releases one slot. Only the worker using that slot receives
 * the next request. The independent index records the original order. */
schedule([], _, _, _, _, _, []).
schedule([G|Gs], Module, I, Q, Free, Answers, [Vars-Result|More]) :-
    (   Free = [T|Rest] -> true
    ;   Rest = [], receive(Q, Answers, T)
    ),
    arg(I, Answers, Result),
    term_variables(G, Vars),
    thread_send_message(T, job(I,Module:G,Vars)),
    J is I+1,
    schedule(Gs, Module, J, Q, Rest, Answers, More).

receive(Q, Answers, T) :-
    thread_get_message(Q, Reply),
    (   Reply = done(T,I,Vars) -> arg(I, Answers, Vars)
    ;   Reply = thrown(E) -> throw(E)
    ;   Reply = stopped(Who) -> throw(error(thread_error(Who,stopped),_))
    ;   fail
    ).

/* One reply remains outstanding per worker. */
collect(0, _, _) :- !.
collect(N, Q, Answers) :-
    receive(Q, Answers, _),
    Left is N-1,
    collect(Left, Q, Answers).

publish(Vars-Vars).

/* Only lists of at least two elements need a pool. */
concurrent_maplist(Goal, List) :-
    (   more_than_one(List, N)
    ->  maplist(application(Goal), List, Goals), concurrent(N, Goals, [])
    ;   maplist(once_with(Goal), List)
    ).
concurrent_maplist(Goal, L1, L2) :-
    (   same_length(L1,L2), more_than_one(L1,N)
    ->  maplist(application(Goal), L1, L2, Goals), concurrent(N, Goals, [])
    ;   maplist(once_with(Goal), L1, L2)
    ).
concurrent_maplist(Goal, L1, L2, L3) :-
    (   is_list_or_partial_list(L1), is_list_or_partial_list(L2), is_list_or_partial_list(L3),
        same_length(L1,L2), same_length(L2,L3), more_than_one(L1,N)
    ->  maplist(application(Goal), L1, L2, L3, Goals), concurrent(N, Goals, [])
    ;   maplist(once_with(Goal), L1, L2, L3)
    ).
more_than_one(List, N) :-
    length(List, Length), Length > 1, current_prolog_flag(cpu_count, CPUs), N is min(CPUs,Length).

application(Goal, X, call(Goal,X)).
application(Goal, X, Y, call(Goal,X,Y)).
application(Goal, X, Y, Z, call(Goal,X,Y,Z)).
once_with(Goal, X) :- call(Goal, X), !.
once_with(Goal, X, Y) :- call(Goal, X, Y), !.
once_with(Goal, X, Y, Z) :- call(Goal, X, Y, Z), !.

/* first_solution(-X, :Goals, +Options): X as the first goal leaves it that has an answer. Variables
 * that are not in X are not bound. A goal that fails or raises an error ends the search, unless on_fail
 * or on_error say that it is to continue. */
first_solution(X, Module:Goals, Options) :-
    is_list_or_partial_list(Options), must_be(list, Goals), must_be(list, Options),
    option(on_fail(OnFail), Options, stop), option(on_error(OnError), Options, stop),
    maplist(solver(Module, X, OnFail, OnError, Reply), Goals, Solvers),
    once('$interleave'(Solvers, Reply)),
    solution(Reply, X).

/* Each worker gets its own variables, including the conditions on
 * captured variables. Only the chosen template crosses back. */
solver(Module, X, OnFail, OnError, Reply, Goal,
       thread:trial(Init, Module:Call, Template, OnFail, OnError, Reply)) :-
    copy_term(X-Goal, Template-Call, Init).

trial(Init, Goal, Template, OnFail, OnError, Reply) :-
    catch((   maplist(call, Init), call(Goal)
          ->  copy_term(Template, Answer, Conditions), Reply = answer(Answer, Conditions)
          ;   \+ OnFail \= stop, Reply = failed
          ), Error, (\+ OnError \= stop, Reply = thrown(Error))).

solution(answer(Answer, Conditions), X) :- maplist(call, Conditions), X = Answer.
solution(thrown(Error), _) :- throw(Error).

/* Each request owns a private reply channel. Matching the returned
 * variables runs in the caller, outside the protected wait. An expired
 * request must never interrupt a later call to the same worker. */
:- thread_local serving/1.

call_in_thread(Thread, Goal) :- call_in_thread(Thread, Goal, []).
call_in_thread(Thread, Goal, _) :- nonvar(Thread), thread_self(Thread), !, once(Goal).
call_in_thread(Thread, Goal, Options0) :-
    must_be(nonvar, Thread), meta_options(is_meta, Options0, Options),
    term_variables(Goal, Vars),
    setup_call_cleanup(message_queue_create(Q),
        request(Thread, Goal, Vars, Options, Q, Result),
        release_request(Thread, Q, Result)),
    reply(Result, Vars, Options).
is_meta(on_timeout).

request(T, Goal, Vars, Options, Q, Result) :-
    '$thread_interrupt'(T, answer(Q, Goal, Vars), Q),
    catch(( thread_get_message(Q, Result, Options) -> true ; Result = timeout ),
          error(existence_error(message_queue,Q),_),
          throw(error(existence_error(thread,T),context(system:thread_signal/2,_)))).

release_request(T, Q, Result) :-
    message_queue_destroy(Q),
    (   nonvar(Result), Result \== timeout -> true
    ;   catch(thread_signal(T, cancel(Q)), _, true)
    ).

/* Release is protected, including on an exception. The request key
 * cannot be reused when the target outlives its caller. */
answer(Q, Goal, Vars) :-
    setup_call_cleanup(
        ( catch(message_queue_property(Q,size(_)), error(existence_error(message_queue,_),_), fail),
          asserta(serving(Q), Ref) ),
        catch(( call(Goal) -> Reply = value(Vars) ; Reply = failed ), E, Reply = thrown(E)),
        erase(Ref)),
    catch(thread_send_message(Q, Reply), error(existence_error(message_queue,_),_), true).

cancel(Q) :-
    ( serving(Q) -> throw(stop(Q)) ; true ).

reply(value(Vars), Vars, _).
reply(thrown(E), _, _) :- throw(E).
reply(timeout, _, Options) :-
    option(on_timeout(Late), Options, throw(time_limit_exceeded)), call(Late).
