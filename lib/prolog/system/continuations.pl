:- module(system_continuations, [reset/3, call_continuation/1]).
:- meta_predicate reset(0, ?, -).
:- '$looks_ahead'.

/* reset(:Goal, ?Ball, -Continuation). shift/1 looks for '$reset_end'(Ball, Continuation) among the goals
 * that are still to be done. It makes a term of those before it and goes on after it. */
reset(Goal, Ball, Continuation) :- call(Goal), '$reset_end'(Ball, Continuation).
'$reset_end'(_, 0).

call_continuation([]).
call_continuation([Goal|Goals]) :- ( Goals == [] -> call(user:Goal) ; call(user:Goal), call_continuation(Goals) ).
