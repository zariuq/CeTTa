:- module(time, [call_with_time_limit/2, call_with_time_limit/3]).
:- meta_predicate call_with_time_limit(+,0), call_with_time_limit(+,0,+).

% Each alarm belongs to the protected call. Only its first proof escapes.
call_with_time_limit(Seconds, Goal) :-
    timed(Seconds, Goal, time_limit_exceeded).
call_with_time_limit(Seconds, Goal, Context) :-
    timed(Seconds, Goal, time_limit_exceeded(Context)).

timed(Seconds, Goal, Ball) :-
    ( catch(Seconds > 0, error(E,_), throw(error(E,context(time:call_with_time_limit/3,_))))
    -> ( number(Seconds) -> true
       ; throw(error(type_error(number,Seconds),context(time:alarm/4,_)))
       ),
       strip_module(Goal, _, Plain),
       ( var(Plain) -> throw(error(instantiation_error,context(time:run_alarm_goal/2,_)))
       ; callable(Plain) -> '$with_time_limit'(Goal, Seconds, Ball)
       ; throw(error(type_error(callable,Plain),context(time:run_alarm_goal/2,_)))
       )
    ; throw(time_limit_exceeded)
    ).
