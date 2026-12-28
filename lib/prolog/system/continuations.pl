:- module(system_continuations, [reset/3, call_continuation/1, engine_next_reified/2,
                                  thread_at_exit/1, thread_exit/1, '$run_thread'/2, '$run_thread'/3]).
:- meta_predicate reset(0, ?, -), thread_at_exit(0).
:- '$looks_ahead'.

/* reset(:Goal, ?Ball, -Continuation). shift/1 looks for '$reset_end'(Ball, Continuation) among the goals
 * that are still to be done. It makes a term of those before it and goes on after it. */
reset(Goal, Ball, Continuation) :- call(Goal), '$reset_end'(Ball, Continuation).
'$reset_end'(_, 0).

call_continuation([]).
call_continuation([Goal|Goals]) :- ( Goals == [] -> call(user:Goal) ; call(user:Goal), call_continuation(Goals) ).

/* Matching the reified result happens after the query has advanced.
 * A mismatch still consumes the answer. */
engine_next_reified(Engine, Result) :-
    catch((engine_next(Engine, Value) -> Reply = the(Value) ; Reply = no),
          Error, Reply = throw(Error)),
    Result = Reply.

/* A worker computes one proof. Its goal has its own cleanup extent
 * even if it exits by exception or an explicit thread_exit/1. */
'$run_thread'(Goal, AtExit) :-
    ( AtExit == true -> true ; thread_at_exit(AtExit) ),
    '$run_thread'(Goal, true, true).

'$run_thread'(Goal, AtExit, Release) :-
    thread_self(Self),
    setup_call_cleanup(true,
                       ( '$start_thread'(Self), once(Goal) ),
                       finish_thread(Self, Release, AtExit)).

thread_at_exit(Goal) :-
    strip_module(Goal, _, Plain),
    (   callable(Plain) -> prolog_listen(this_thread_exit, Goal)
    ;   throw(error(type_error(callable,Goal), context(system:thread_at_exit/1,_)))
    ).

thread_exit(Term) :- throw(unwind(thread_exit(Term))).

finish_thread(Self, Release, AtExit) :-
    (   current_module(system_listen)
    ->  catch(ignore('$event'(this_thread_exit, [])), _, true)
    ;   true
    ),
    call(Release),
    ( AtExit == true -> true ; catch(ignore(AtExit), _, true) ),
    (   current_module(system_listen)
    ->  catch(ignore('$event'(thread_exit, [Self])), _, true)
    ;   true
    ).
