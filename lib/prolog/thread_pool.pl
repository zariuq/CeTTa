/* A pool name can be reused while its former members are running. The
 * declaration's clause reference is the identity of this particular pool.
 * The directory mutex is never held while waiting for a worker or running
 * a user's goal. */
:- module(thread_pool, [thread_pool_create/3, thread_pool_destroy/1, current_thread_pool/1,
                        thread_pool_property/2, thread_create_in_pool/4]).
:- meta_predicate thread_create_in_pool(+,0,-,:).
:- autoload(library(lists), [member/2,memberchk/2]).
:- autoload(library(error), [must_be/2, existence_error/2, permission_error/3, resource_error/1]).
:- autoload(library(option), [option/3, select_option/4, meta_options/3, merge_options/3]).
:- multifile create_pool/1.
:- dynamic pool/4, running/2, request/3.

thread_pool_create(Name, Size, Options0) :-
    must_be(list, Options0), must_be(ground, Name), must_be(nonneg, Size),
    copy_term(Options0, Options),
    option(backlog(Backlog), Options, infinite),
    ( \+ Backlog \= infinite -> Max = infinite ; Max is Backlog ),
    with_mutex('$thread_pool',
        ( pool(Name, _, _, _) -> permission_error(create, thread_pool, Name)
        ; assertz(pool(Name, Size, Options, Max))
        )).

thread_pool_destroy(Name) :-
    with_mutex('$thread_pool', sig_atomic(destroy(Name))).

destroy(Name) :-
    ( ground(Name), clause(pool(Name, _, _, _), true, Id) ->
        erase(Id), retractall(running(Id, _)),
        forall(retract(request(Id, Ticket, State)),
               ( State == waiting -> thread_send_message(Ticket, closed) ; true ))
    ; existence_error(thread_pool, Name)
    ).

/* The pools come in the standard order of their names. */
current_thread_pool(Name) :- ground(Name), !, pool(Name, _, _, _).
current_thread_pool(Name) :- findall(P, pool(P, _, _, _), Ps), msort(Ps, Names), member(Name, Names).

thread_pool_property(Name, Prop) :-
    with_mutex('$thread_pool', findall(Name-S, snapshot(Name, S), States0)),
    keysort(States0, States), member(Name-Properties, States),
    ( var(Prop) -> member(Prop, Properties) ; memberchk(Prop, Properties) ).

snapshot(Name, [options(Options),backlog(Waiting),free(Free),size(Size),
                running(Count),members(Members)]) :-
    clause(pool(Name, Size, Options, _), true, Id),
    findall(Thread, running(Id, Thread), Members), length(Members, Count),
    queued(Id, waiting, Waiting), queued(Id, reserved, Reserved),
    Free is Size-Count-Reserved.

queued(Id, State, N) :- findall(1, request(Id, _, State), L), length(L, N).

thread_create_in_pool(Name, Goal, Thread, Options) :-
    meta_options(is_meta, Options, Qualified), must_be(nonvar, Name),
    ( ground(Name), current_thread_pool(Name) -> true ; once(create_pool(Name)) -> true
    ; existence_error(thread_pool, Name)
    ),
    setup_call_cleanup(message_queue_create(Ticket),
        ( with_mutex('$thread_pool', reserve(Name, Ticket, Qualified, Id, State, Settings)),
          await(State, Ticket, Name),
          with_mutex('$thread_pool', sig_atomic(start(Name, Id, Ticket, Goal, Thread, Settings)))
        ),
        call_cleanup(with_mutex('$thread_pool', cancel(Ticket)), message_queue_destroy(Ticket))).

is_meta(at_exit).

reserve(Name, Ticket, Options, Id, State, Settings) :-
    ( clause(pool(Name, Size, Defaults, Max), true, Id) -> true
    ; existence_error(thread_pool, Name)
    ),
    merge_options(Options, Defaults, All),
    select_option(wait(Wait), All, Rest, true),
    select_option(backlog(_), Rest, Settings, infinite),
    findall(1, running(Id, _), Members), length(Members, Active),
    queued(Id, reserved, Held),
    ( Active+Held < Size -> State = reserved
    ; \+ Wait \= true, ( Max == infinite -> true ; queued(Id, waiting, N), N < Max ) ->
        State = waiting
    ; resource_error(threads_in_pool(Name))
    ),
    assertz(request(Id, Ticket, State)).

await(reserved, _, _).
await(waiting, Ticket, Name) :-
    thread_get_message(Ticket, Reply),
    ( Reply == ready -> true ; existence_error(thread_pool, Name) ).

start(Name, Id, Ticket, Goal, Thread, Options) :-
    ( request(Id, Ticket, reserved) -> true ; existence_error(thread_pool, Name) ),
    '$thread_create'(Goal, Thread, Options, departed(Id)),
    asserta(running(Id, Thread)),
    retractall(request(Id, Ticket, reserved)).

% The caller owns a reservation until creation succeeds. After that only
% the worker's cleanup can return the slot. Neither a rejected creation
% nor a cancelled wait can strand the next caller in the queue.
cancel(Ticket) :-
    ( retract(request(Id, Ticket, reserved)) -> advance(Id)
    ; retractall(request(_, Ticket, waiting))
    ).

departed(Id) :-
    thread_self(Self),
    with_mutex('$thread_pool',
        ( retract(running(Id, Self)) -> advance(Id) ; true )).

advance(Id) :-
    ( retract(request(Id, Ticket, waiting)) ->
        assertz(request(Id, Ticket, reserved)),
        thread_send_message(Ticket, ready)
    ; true
    ).
