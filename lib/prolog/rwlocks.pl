/* A lock protects its directory only during admission and release.
 * The protected computation runs outside that mutex. Each pending
 * request owns a private queue until it leaves the directory. */
:- module(rwlocks, [with_rwlock/3, with_rwlock/4]).
:- meta_predicate with_rwlock(+,0,+), with_rwlock(+,0,+,+).
:- autoload(library(error), [must_be/2,type_error/2]).
:- autoload(library(option), [option/2]).
:- dynamic access/3, waiting/4.

with_rwlock(Key, Goal, Mode) :- with_rwlock(Key, Goal, Mode, []).
with_rwlock(Key, Goal, Spec, Options) :-
    must_be(atom, Key),
    mode(Spec, Mode, Priority),
    setup_call_cleanup(
        message_queue_create(Ticket),
        ( with_mutex(Key, register(Key, Mode, Priority, Ticket, State)),
          await(State, Ticket, Options),
          once(Goal)
        ),
        call_cleanup(with_mutex(Key, release(Key, Ticket)),
                     message_queue_destroy(Ticket))).

mode(Spec, Mode, Priority) :-
    ( Spec == read -> Mode = read, Priority = 100
    ; Spec == write -> Mode = write, Priority = 200
    ; nonvar(Spec), Spec = read(P), number(P) -> Mode = read, Priority = P
    ; nonvar(Spec), Spec = write(P), number(P) -> Mode = write, Priority = P
    ; type_error(rwlock_mode, Spec)
    ).

compatible(Key, read) :- \+ access(Key, write, _).
compatible(Key, write) :- \+ access(Key, _, _).

eligible(Key, Mode, Priority) :-
    compatible(Key, Mode),
    \+ (waiting(Key, _, Higher, _), Higher > Priority).

register(Key, Mode, Priority, Ticket, State) :-
    ( eligible(Key, Mode, Priority) ->
        assertz(access(Key, Mode, Ticket)), State = active
    ; assertz(waiting(Key, Mode, Priority, Ticket)), State = queued
    ).

await(active, _, _).
await(queued, Ticket, Options) :-
    ( option(deadline(At), Options) -> Limit = [deadline(At)]
    ; option(timeout(Interval), Options) -> Seconds is Interval, Limit = [timeout(Seconds)]
    ; Limit = []
    ),
    ( thread_get_message(Ticket, granted, Limit) -> true
    ; throw(time_limit_exceeded(rwlock))
    ).

% A timeout or signal can cross a grant. Removing both possible states
% also wakes a reader held back solely by a departing high priority writer.
release(Key, Ticket) :-
    retractall(waiting(Key, _, _, Ticket)),
    retractall(access(Key, _, Ticket)),
    grant(Key).

grant(Key) :-
    ( waiting(Key, Mode, Priority, Ticket), eligible(Key, Mode, Priority) ->
        assertz(access(Key, Mode, Ticket)),
        retract(waiting(Key, Mode, Priority, Ticket)),
        thread_send_message(Ticket, granted),
        grant(Key)
    ; true
    ).
