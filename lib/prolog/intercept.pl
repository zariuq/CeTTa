/* Signals that a goal sends to the ones around it. Unlike an exception, a
 * signal does not end the goal that sends it. */
:- module(intercept, [intercept/3, intercept/4, intercept_all/4, nb_intercept_all/4,
                      send_signal/1, send_silent_signal/1]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- meta_predicate intercept(0, ?, 0), intercept(0, ?, 1, ?), intercept_all(?, 0, ?, -),
                  nb_intercept_all(?, 0, ?, -).

/* The handlers around the running goal, innermost first, each as
 * handler(Ball, Goal, How). */
handlers(Handlers) :-
    ( nb_current('$handlers_of_signals', Handlers0) -> Handlers = Handlers0 ; Handlers = [] ).

/* intercept(:Goal, ?Ball, :Handler): run Goal. For a signal that unifies with
 * a copy of Ball the same copy of Handler runs, in place of the call that
 * sends it. */
intercept(Goal, Ball, Handler) :-
    intercept_by(Goal, handler(Ball, Handler, alone)).

/* intercept(:Goal, ?Ball, :Handler, +Argument): Argument is not copied, but
 * added to the copy of Handler. */
intercept(Goal, Ball, Handler, Argument) :-
    intercept_by(Goal, handler(Ball, Handler, with(Argument))).

/* A goal that is left with an alternative has its handler again when it is
 * taken. */
intercept_by(Goal, Handler) :-
    handlers(Outer),
    b_setval('$handlers_of_signals', [Handler|Outer]),
    call(Goal),
    b_setval('$handlers_of_signals', Outer).

/* send_signal(+Signal): the innermost handler for it runs, within the goal
 * that sends it. A signal of the handler itself finds the same handlers. */
send_signal(Signal) :-
    must_be(nonvar, Signal),
    handlers(Handlers),
    (   handler_of(Handlers, Signal, Goal)
    ->  call(Goal)
    ;   throw(error(unintercepted_signal(Signal), _))
    ).

/* The same, but a signal without a handler does nothing. */
send_silent_signal(Signal) :-
    must_be(nonvar, Signal),
    handlers(Handlers),
    ( handler_of(Handlers, Signal, Goal) -> call(Goal) ; true ).

handler_of([handler(Ball, Handler, How)|Outer], Signal, Goal) :-
    copy_term(Ball-Handler, Signal0-Goal0),
    (   Signal0 = Signal
    ->  ( How = with(Argument) -> Goal = call(Goal0, Argument) ; Goal = Goal0 )
    ;   handler_of(Outer, Signal, Goal)
    ).

/* intercept_all(+Template, :Goal, ?Ball, -List): List has the instance of
 * Template for each signal that Goal sends and that unifies with Ball. On
 * backtracking into Goal it loses those sent since. */
intercept_all(Template, Goal, Ball, List) :-
    Sent = sent([]),
    intercept(Goal, Ball, intercept:sent(Template), Sent),
    arg(1, Sent, Reversed),
    reverse(Reversed, List).

sent(X, Sent) :-
    Sent = sent(Xs),
    setarg(1, Sent, [X|Xs]).

/* The same, but the signals of all attempts stay. */
nb_intercept_all(Template, Goal, Ball, List) :-
    Sent = sent([]),
    intercept(Goal, Ball, intercept:nb_sent(Template), Sent),
    arg(1, Sent, Reversed),
    reverse(Reversed, List).

nb_sent(X0, Sent) :-
    duplicate_term(X0, X),
    Sent = sent(Xs),
    nb_linkarg(1, Sent, [X|Xs]).
