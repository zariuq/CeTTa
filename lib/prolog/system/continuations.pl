:- module(system_continuations, [reset/3, call_continuation/1, engine_next_reified/2,
                                  thread_at_exit/1, thread_exit/1, '$run_thread'/2, '$run_thread'/3,
                                  thread_wait/2, thread_update/2, thread_idle/2,
                                  set_prolog_gc_thread/1]).
:- meta_predicate reset(0, ?, -), thread_at_exit(0), thread_wait(0, :), thread_update(0, :),
                  thread_idle(0,+).
:- '$looks_ahead'.

thread_idle(Goal,Duration) :-
    ( var(Duration) -> throw(error(instantiation_error,_))
    ; Duration == long -> garbage_collect
    ; atom(Duration) -> true
    ; Duration == [] -> true
    ; throw(error(type_error(atom,Duration),_)) ),
    trim_stacks,
    once(Goal).

% Stopping a current collector leaves the scheduling preference intact.
set_prolog_gc_thread(Status) :-
    ( var(Status) -> throw(error(instantiation_error,_))
    ; Status == stop -> '$stop_collector'
    ; (Status == true ; Status == false) -> set_prolog_flag(gc_thread,Status)
    ; throw(error(domain_error(gc_thread,Status),_)) ).

/* reset(:Goal, ?Ball, -Continuation). shift/1 looks for '$reset_end'(Ball, Continuation) among the goals
 * that are still to be done. It makes a term of those before it and goes on after it. */
reset(_, _, Continuation) :- nonvar(Continuation), !, uninstantiation_error(Continuation).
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
    setup_call_catcher_cleanup(true,
                               ( '$start_thread'(Self), once(Goal) ),
                               End,
                               ( told_end(End, Self, Goal), finish_thread(Self, Release, AtExit) )).

/* Nobody asks a detached thread how it ended. */
told_end(End, Self, Goal) :-
    (   unexpected(End, How), thread_property(Self, detached(true))
    ->  ( Goal = user:Plain -> true ; Plain = Goal ),
        print_message(warning, abnormal_thread_completion(Plain, How))
    ;   true
    ).
unexpected(fail, fail).
unexpected(exception(Ball), exception(Ball)) :-
    \+ ( nonvar(Ball), Ball = unwind(How), nonvar(How), ( How = thread_exit(_) ; How = halt(_) ) ).

thread_at_exit(Goal) :-
    strip_module(Goal, _, Plain),
    (   callable(Plain) -> prolog_listen(this_thread_exit, Goal)
    ;   throw(error(type_error(callable,Goal), context(system:thread_at_exit/1,_)))
    ).

thread_exit(Term) :- throw(unwind(thread_exit(Term))).

% Each trial owns its bindings and the module lock until it commits
% or fails. The sleeping continuation has released both. Recording
% the version before the call also covers updates made by that call.
thread_wait(Goal, Options) :-
    '$wait_setup'(Goal, Options, Lock, Plan, Modified),
    wait_again(Lock, Plan, Goal, Modified).

wait_again(Lock, Plan, Goal, Modified) :-
    with_mutex(Lock, trial(Plan, Goal, Modified, Outcome)),
    ( Outcome == done -> true
    ; '$wait_event'(Plan, Outcome), wait_again(Lock, Plan, Goal, Modified)
    ).

trial(Plan, Goal, Modified, Outcome) :-
    '$wait_mark'(Plan, Mark, Changes),
    ( Modified = Changes, call(Goal) -> Outcome = done ; Outcome = Mark ).

thread_update(Goal, Options) :-
    '$update_setup'(Options, Lock, Notice),
    with_mutex(Lock, setup_call_cleanup(true, once(Goal), '$update_notice'(Notice))).

finish_thread(Self, Release, AtExit) :-
    (   current_module(system_listen)
    ->  at_end('$event'(this_thread_exit, []))
    ;   true
    ),
    call(Release),
    ( AtExit == true -> true ; at_end(AtExit) ),
    (   current_module(system_listen)
    ->  at_end('$event'(thread_exit, [Self]))
    ;   true
    ).
at_end(Goal) :- catch(ignore(Goal), Ball, print_message(warning, goal_at_thread_exit(Ball))).
