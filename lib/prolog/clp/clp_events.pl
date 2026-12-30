/* Events of variables. A goal that subscribes to an event of a variable runs
 * whenever that event is notified, until the subscription ends. */
:- module(clp_events, [notify/2, subscribe/4, unsubscribe/2]).

% subscribe(+Var, +Event, +Subscriber, +Goal). Goal names its own module.
subscribe(X, Event, Subscriber, Goal) :-
    ( get_attr(X, clp_events, Entries) -> true ; Entries = [] ),
    put_attr(X, clp_events, [entry(Event, Subscriber, Goal)|Entries]).

% notify(+Var, +Event): the goals run in turn, the latest first.
notify(X, Event) :- ( attvar(X), get_attr(X, clp_events, Entries) -> run(Entries, Event) ; true ).
run([], _).
run([entry(E, _, Goal)|Entries], Event) :- ( E == Event -> call(Goal) ; true ), run(Entries, Event).

% unsubscribe(+Var, +Subscriber): the latest subscription of the subscriber ends.
unsubscribe(X, Subscriber) :-
    ( attvar(X), get_attr(X, clp_events, Entries) -> without(Entries, Subscriber, Rest), put_attr(X, clp_events, Rest) ; true ).
without([], _, []).
without([Entry|Entries], Subscriber, Rest) :-
    Entry = entry(_, S, _), ( S == Subscriber -> Rest = Entries ; Rest = [Entry|More], without(Entries, Subscriber, More) ).

% Two variables that become one have the subscriptions of both. A value is no event.
attr_unify_hook(Entries, Y) :-
    (   attvar(Y), get_attr(Y, clp_events, Others) -> joined(Others, Entries, All), put_attr(Y, clp_events, All)
    ;   var(Y) -> put_attr(Y, clp_events, Entries)
    ;   true
    ).
joined([], Entries, Entries).
joined([Entry|Others], Entries, [Entry|All]) :- joined(Others, Entries, All).
