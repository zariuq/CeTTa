% Goals that are called when a predicate changes, a record is erased or a
% query is aborted: prolog_listen/2,3, prolog_unlisten/2.
:- module(system_listen, [
    prolog_listen/2, prolog_listen/3, prolog_unlisten/2,
    '$event'/2, '$added'/3, '$removed'/2, '$emptied'/2, '$erased'/1
]).
:- autoload(library(lists)).
:- meta_predicate prolog_listen(:, :), prolog_listen(:, :, +), prolog_unlisten(:, :).

/* A channel is an event of the engine (an atom) or a predicate Module:Name/Arity.
 * handlers(Channel, Handlers) has a term handler(Name, Closure) for each goal,
 * in the order in which they are called; Name is unbound if it has none. */
:- dynamic shared_handlers/2.
:- thread_local exit_handlers/1.
handlers(this_thread_exit, Handlers) :- !, exit_handlers(Handlers).
handlers(Channel, Handlers) :- shared_handlers(Channel, Handlers).
take_handlers(this_thread_exit, Handlers) :- !, retract(exit_handlers(Handlers)).
take_handlers(Channel, Handlers) :- retract(shared_handlers(Channel, Handlers)).
save_handlers(this_thread_exit, Handlers) :- !, assertz(exit_handlers(Handlers)).
save_handlers(Channel, Handlers) :- assertz(shared_handlers(Channel, Handlers)).

prolog_listen(Channel, Closure) :-
    listen(Channel, Closure, [], prolog_listen/2).
prolog_listen(Channel, Closure, Options) :-
    listen(Channel, Closure, Options, prolog_listen/3).

listen(Channel0, Closure0, Options, Predicate) :-
    '$option_values'(Options, [as-atom, name-atom], [As, Name], Predicate),
    (   var(As) -> Place = first
    ;   memberchk(As, [first, last]) -> Place = As
    ;   wrong(domain_error(as, As), Predicate)
    ),
    channel(Channel0, Channel, Predicate),
    closure(Closure0, Channel, Closure, Predicate),
    '$watch'(Channel, Old, true),
    transaction(add_handler(Old, Channel, Place, handler(Name, Closure))).

add_handler(Old, Channel, Place, Handler) :-
    (   take_handlers(Channel, Handlers0), Old == true -> true
    ;   Handlers0 = []
    ),
    added(Place, Handler, Handlers0, Handlers),
    save_handlers(Channel, Handlers).

% A handler takes the place of the one that has its name.
added(Place, Handler, Handlers0, Handlers) :-
    Handler = handler(Name, _),
    (   nonvar(Name), append(Before, [handler(Name0, _)|After], Handlers0), Name0 == Name
    ->  append(Before, [Handler|After], Handlers)
    ;   Place == first
    ->  Handlers = [Handler|Handlers0]
    ;   append(Handlers0, [Handler], Handlers)
    ).

prolog_unlisten(Channel0, Closure0) :-
    channel(Channel0, Channel, prolog_unlisten/2),
    (   handlers(Channel, Handlers0)
    ->  closure(Closure0, Channel, Closure, prolog_unlisten/2),
        others(Handlers0, Closure, Handlers, Closure),
        transaction(put_handlers(Channel, Handlers)),
        (   Handlers == [] -> '$watch'(Channel, _, false) ; true   )
    ;   true
    ).

put_handlers(Channel, Handlers) :-
    ignore(take_handlers(Channel, _)),
    (   Handlers == [] -> true ; save_handlers(Channel, Handlers)   ).

/* others(+Handlers, +Pattern, -Others, -Last): Others are those whose closures
 * do not match. What the variables of the pattern become stays until a closure
 * does not match; Last is the pattern as it is at the end. */
others(Handlers, Pattern, Others, Last) :-
    copy_term(Pattern, Closure),
    others(Handlers, Pattern, Closure, Others, Last).

others([], _, Closure, [], Closure).
others([handler(_, Closure)|Handlers], Pattern, Closure, Others, Last) :- !,
    others(Handlers, Pattern, Closure, Others, Last).
others([Handler|Handlers], Pattern, _, [Handler|Others], Last) :-
    others(Handlers, Pattern, Others, Last).

/* A name stands for the predicate that is called, whatever module it is seen
 * from. */
closure(Closure0, Channel, Home:Closure, Predicate) :-
    strip_module(Closure0, Module, Closure),
    (   atom(Closure)
    ->  arguments(Channel, Arity), '$home_module'(Module, Closure, Arity, Home)
    ;   callable(Closure), Closure \== [] -> Home = Module
    ;   Closure0 = user:Plain -> wrong_closure(Plain, Predicate)
    ;   wrong_closure(Closure0, Predicate)
    ).
wrong_closure(Closure, Predicate) :-
    (   var(Closure) -> wrong(instantiation_error, Predicate)
    ;   wrong(type_error(callable, Closure), Predicate)
    ).

% A predicate is the one that a call in the module finds, or else its own.
channel(Term, Channel, Predicate) :-
    strip_module(Term, Module, Plain),
    (   var(Plain) -> wrong(instantiation_error, Predicate)
    ;   event(Plain, _) -> Channel = Plain
    ;   atom(Plain) -> wrong(domain_error(event, Plain), Predicate)
    ;   \+ compound(Plain) -> wrong(type_error(callable, Plain), Predicate)
    ;   '$indicated'(Module:Plain, _, Name, Arity, Predicate),
        '$home_module'(Module, Name, Arity, Home),
        Channel = Home:Name/Arity
    ).

% event(Event, Arguments) gives the arity of each event.
event(abort, 0).
event(erase, 1).
event(break, 3).
event(frame_finished, 1).
event(thread_exit, 1).
event(thread_start, 1).
event(this_thread_exit, 0).

arguments(_:_, 2) :- !.
arguments(Event, Arity) :- event(Event, Arity).

wrong(Error, Predicate) :- throw(error(Error, context(system:Predicate, _))).

/* '$event'(+Channel, +Arguments): something happens on a channel that '$watch'/3
 * has told the engine. The first handler that fails is the last; then a predicate
 * is not changed. */
'$event'(Channel, Arguments) :-
    (   handlers(Channel, Handlers), \+ told(Handlers, Arguments)
    ->  atom(Channel)
    ;   true
    ).

told([], _).
told([handler(_, Closure)|Handlers], Arguments) :-
    apply(Closure, Arguments), !,
    told(Handlers, Arguments).

% The commit check sees the entire proposed change. Compensation sees
% the restored database. The engine protects a pending exception across
% a compensation call.
transaction_events(_, []).
transaction_events(Mode, [change(Channel, Action, Ref)|More]) :-
    (   Mode == commit -> '$event'(Channel, [Action, Ref])
    ;   '$event'(Channel, [rollback(Action), Ref])
    ),
    transaction_events(Mode, More).

/* The engine calls these. A clause is there when its handlers are told of it, and
 * goes again if one of them fails or throws a ball. */
'$added'(Channel, How, Reference) :-
    (   catch('$event'(Channel, [How, Reference]), Ball, true)
    ->  ( var(Ball) -> true ; '$take_out'(Reference), throw(Ball) )
    ;   '$take_out'(Reference), fail
    ).

'$removed'(Channel, Reference) :-
    '$event'(Channel, [retract, Reference]),
    '$take_out'(Reference).

% retractall/1. It has an end only if it was about every clause.
'$emptied'(Channel, Head) :-
    '$event'(Channel, [retractall, start(Head)]),
    (   clause(Head, _, Reference), erase(Reference), fail
    ;   strip_module(Head, _, Plain), Plain =.. [_|Arguments],
        term_variables(Arguments, Variables), Variables == Arguments
    ->  '$event'(Channel, [retractall, end(Head)])
    ;   true
    ).

% A record is erased whatever its handlers do.
'$erased'(Reference) :-
    ( catch('$event'(erase, [Reference]), Ball, true) -> true ; true ),
    '$take_out'(Reference),
    ( var(Ball) -> true ; throw(Ball) ).
