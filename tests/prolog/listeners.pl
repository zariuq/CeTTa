% Goals that are called when a predicate changes, a record is erased or a
% query is aborted.
:- use_module(laws).
:- discontiguous law/3.
:- dynamic p/1, r/0, s/2, seen/1.

note(Who, Action, Context) :- told(Context, What), assertz(seen(Who-Action-What)).
told(Reference, Head-Body) :- blob(Reference, clause), !, clause(Head, Body, Reference).
told(Context, Context).
a(Action, Context) :- note(a, Action, Context).
b(Action, Context) :- note(b, Action, Context).
fails(Action, Context) :- note(fails, Action, Context), fail.
throws(Action, Context) :- note(throws, Action, Context), throw(ball).
fails_at(Action, Action, Context) :- !, note(fails, Action, Context), fail.
fails_at(_, Action, Context) :- note(at, Action, Context).
twice(Action, Context) :- member(X, [1, 2]), note(X, Action, Context).

% seen(Listeners, Goal, Seen): what they are told while Goal runs.
seen(Listeners, Goal, Seen) :-
    retractall(seen(_)), retractall(p(_)), retractall(s(_, _)),
    forall(member(Channel-Closure, Listeners), prolog_listen(Channel, Closure, [as(last)])),
    ( catch(Goal, Ball, assertz(seen(Ball))) -> true ; assertz(seen(no)) ),
    findall(What, seen(What), Seen),
    forall(member(Channel-Closure, Listeners), prolog_unlisten(Channel, Closure)).
% Those that are left are called in this order.
left(Goal, Left) :- seen([], ( Goal, assertz(p(0)) ), Seen), findall(Who, member(Who-_-_, Seen), Left), clear.
clear :- forall(member(C, [a, b, note(_)]), prolog_unlisten(p/1, C)), forall(member(X, [1, 2, 3]), prolog_unlisten(p/1, note(X))).
ps(Ps) :- findall(X, p(X), Ps).

law(seen([p/1-a], assertz(p(1)), S), S, [[a-assertz-(p(1)-true)]]).
law(seen([p/1-a], ( asserta(p(1)), assert(p(2)), assertz((p(X) :- X > 1)) ), S), S, [[a-asserta-(p(1)-true), a-assertz-(p(2)-true), a-assertz-(p(Ax)-(Ax>1))]]).
law(seen([p/1-a], ( assertz(p(1)), retract(p(1)) ), S), S, [[a-assertz-(p(1)-true), a-retract-(p(1)-true)]]).
law(seen([p/1-a], ( assertz(p(1), R), erase(R) ), S), S, [[a-assertz-(p(1)-true), a-retract-(p(1)-true)]]).
law(seen([p/1-a], retract(p(1)), S), S, [[no]]).
law(seen([r/0-a], ( assertz(r), retract(r) ), S), S, [[a-assertz-(r-true), a-retract-(r-true)]]).
law(seen([s/2-a], assertz(p(1)), S), S, [[]]).
law(seen([p(_)-a], assertz(p(1)), S), S, [[a-assertz-(p(1)-true)]]).
law(seen([(p//1)-a], assertz(p(1, 2, 3)), S), S, [[a-assertz-(p(1, 2, 3)-true)]]).
law(seen([(user:p/1)-a], assertz(p(1)), S), S, [[a-assertz-(p(1)-true)]]).
law(seen([p/1-a, p/1-b], assertz(p(1)), S), S, [[a-assertz-(p(1)-true), b-assertz-(p(1)-true)]]).
law(seen([p/1-twice], assertz(p(1)), S), S, [[1-assertz-(p(1)-true)]]).

% A predicate of another module; one that is not there yet.
law(seen([(m:new(_))-a], ( assertz(m:new(1)), assertz(new(1)) ), S), S, [[a-assertz-((m:new(1))-true)]]).
law(seen([(m:newer/1)-a], ( assertz(m:newer(1)), assertz(newer(1)) ), S), S, [[a-assertz-((m:newer(1))-true)]]).

% retractall/1 tells where it begins, and if it empties the predicate also
% where it ends.
law(seen([p/1-a], ( assertz(p(1)), assertz(p(2)), retractall(p(_)) ), S), S, [[a-assertz-(p(1)-true), a-assertz-(p(2)-true), a-retractall-start(user:p(_)), a-retract-(p(1)-true), a-retract-(p(2)-true), a-retractall-end(user:p(_))]]).
law(seen([p/1-a], ( assertz(p(1)), assertz(p(2)), retractall(p(2)) ), S), S, [[a-assertz-(p(1)-true), a-assertz-(p(2)-true), a-retractall-start(user:p(2)), a-retract-(p(2)-true)]]).
law(seen([p/1-a], retractall(p(_)), S), S, [[a-retractall-start(user:p(_)), a-retractall-end(user:p(_))]]).
law(seen([s/2-a], retractall(s(X, X)), S), S, [[a-retractall-start(user:s(Ax, Ax))]]).

% A handler that fails or throws prevents the change, and those after it are
% not called.
law((seen([p/1-a, p/1-fails, p/1-b], assertz(p(1)), S), ps(L)), S-L, [[a-assertz-(p(1)-true), fails-assertz-(p(1)-true), no]-[]]).
law((seen([p/1-throws, p/1-b], assertz(p(1)), S), ps(L)), S-L, [[throws-assertz-(p(1)-true), ball]-[]]).
law((seen([p/1-fails_at(retract)], ( assertz(p(1)), assertz(p(2)), ( retract(p(_)) -> true ; true ) ), S), ps(L)), S-L, [[at-assertz-(p(1)-true), at-assertz-(p(2)-true), fails-retract-(p(1)-true), fails-retract-(p(2)-true)]-[1, 2]]).
law((seen([p/1-fails_at(retract)], ( assertz(p(1)), assertz(p(2)), retractall(p(_)) ), S), ps(L)), S-L, [[at-assertz-(p(1)-true), at-assertz-(p(2)-true), at-retractall-start(user:p(_)), fails-retract-(p(1)-true), fails-retract-(p(2)-true), at-retractall-end(user:p(_))]-[1, 2]]).
law((seen([p/1-fails_at(retractall)], ( assertz(p(1)), retractall(p(_)) ), S), ps(L)), S-L, [[at-assertz-(p(1)-true), fails-retractall-start(user:p(_)), no]-[1]]).
law((seen([p/1-fails_at(retract)], ( assertz(p(1), R), erase(R) ), S), ps(L)), S-L, [[at-assertz-(p(1)-true), fails-retract-(p(1)-true), no]-[1]]).

% The clause is there when a handler is told of it.
sees(Action, _) :- ps(L), assertz(seen(Action-L)).
law(seen([p/1-sees], ( assertz(p(1)), assertz(p(2)), retract(p(1)) ), S), S, [[assertz-[1], assertz-[1, 2], retract-[1, 2]]]).
down(assertz, R) :- clause(p(X), true, R), note(X, down, x), ( X > 0 -> Y is X - 1, assertz(p(Y)) ; true ).
down(retractall, _).
down(retract, _).
law((seen([p/1-down], assertz(p(3)), S), ps(L)), S-L, [[3-down-x, 2-down-x, 1-down-x, 0-down-x]-[3, 2, 1, 0]]).

% Order and names.
law(left(( prolog_listen(p/1, a), prolog_listen(p/1, b) ), L), L, [[b, a]]).
law(left(( prolog_listen(p/1, a), prolog_listen(p/1, b, [as(last)]) ), L), L, [[a, b]]).
law(left(( prolog_listen(p/1, a), prolog_listen(p/1, a) ), L), L, [[a, a]]).
law(left(( prolog_listen(p/1, a, [name(x)]), prolog_listen(p/1, b, [name(y)]) ), L), L, [[b, a]]).
law(left(( prolog_listen(p/1, a), prolog_listen(p/1, a), prolog_listen(p/1, b), prolog_unlisten(p/1, a) ), L), L, [[b]]).
law(left(( prolog_listen(p/1, a), prolog_unlisten(p/1, b) ), L), L, [[a]]).
law(left(( prolog_listen(p/1, a), prolog_unlisten(p/1, m:a) ), L), L, [[]]).
law(left(( forall(member(X, [1, 2, 3]), prolog_listen(p/1, note(X))), prolog_unlisten(p/1, note(2)) ), L), L, [[3, 1]]).
law((prolog_listen(p/1, note(1)), prolog_unlisten(p/1, note(X))), X, [1]).
law(prolog_unlisten(nosuch/7, a), x, [x]).
% What happens to a predicate that is abolished is no longer told.
:- dynamic gone/1.
law(seen([gone/1-a], ( abolish(gone/1), assertz(gone(1)) ), S), S, [[]]).

% Records.
erased(R) :- recorded(K, V, R), assertz(seen(K-V)).
erased_too(_) :- assertz(seen(too)), fail.
not_erased(_) :- throw(ball).
law(seen([erase-erased], ( recordz(k, 1, R), erase(R) ), S), S, [[k-1]]).
law(seen([erase-erased_too, erase-erased], ( recordz(k, 1, R), erase(R) ), S), S, [[too]]).
law((seen([erase-not_erased], ( recordz(k, 1, R), erase(R) ), S), findall(V, recorded(k, V), L)), S-L, [[ball]-[]]).
law(seen([erase-erased], ( assertz(p(1), R), erase(R) ), S), S, [[]]).

% Channels.
law((member(C, [abort, erase, break, frame_finished, thread_exit, thread_start, this_thread_exit]), prolog_listen(C, true), prolog_unlisten(C, true)), C, [abort, erase, break, frame_finished, thread_exit, thread_start, this_thread_exit]).
law(prolog_listen(_, a), x, raises(instantiation_error)).
law(prolog_listen(no_event, a), x, raises(domain_error(event, no_event))).
law(prolog_listen(1, a), x, raises(type_error(callable, 1))).
law(prolog_listen("p/1", a), x, raises(type_error(callable, "p/1"))).
law(prolog_listen(p/_, a), x, raises(instantiation_error)).
law(prolog_listen(_/1, a), x, raises(instantiation_error)).
law(prolog_listen(p/a, a), x, raises(type_error(integer, a))).
law(prolog_listen(p/(-1), a), x, raises(domain_error(not_less_than_zero, -1))).
law(prolog_listen(1/1, a), x, raises(type_error(atom, 1))).
law(prolog_listen((m:p)/1, a), x, raises(type_error(atom, m:p))).
law(prolog_listen(p/1, _), x, raises(instantiation_error)).
law(prolog_listen(p/1, 1), x, raises(type_error(callable, 1))).
law(prolog_listen(p/1, "a"), x, raises(type_error(callable, "a"))).
law(prolog_listen(p/1, a, _), x, raises(instantiation_error)).
law(prolog_listen(p/1, a, foo), x, raises(type_error(list, foo))).
law(prolog_listen(p/1, a, [as(foo)]), x, raises(domain_error(as, foo))).
law(prolog_listen(p/1, a, [as(_)]), x, raises(instantiation_error)).
law(prolog_listen(p/1, a, [name(1)]), x, raises(type_error(atom, 1))).
law(prolog_listen(p/1, a, [name(_)]), x, raises(instantiation_error)).
law(prolog_unlisten(_, a), x, raises(instantiation_error)).
law(prolog_unlisten(no_event, a), x, raises(domain_error(event, no_event))).
refused(Goal, Error) :- prolog_listen(p/1, a), catch(Goal, error(Error0, _), true), clear, Error = Error0.
law(refused(prolog_unlisten(p/1, _), E), E, [instantiation_error]).
law(refused(prolog_unlisten(p/1, 1), E), E, [type_error(callable, 1)]).
% If nobody listens, it does not matter who is not to.
law(prolog_unlisten(nobody/1, _), x, [x]).

% The clauses that a text adds, also if one of them assigns to terms.
loaded(Name, Lines) :-
    atomics_to_string(Lines, Text),
    setup_call_cleanup(open_string(Text, S), load_files(user:Name, [stream(S), silent(true)]),
                       close(S)).
law(seen([q1/1-a], loaded(plain_text, ["q1(1). ", "q1(X) :- X > 1. ", "q1(3)."]), S), S,
    [[a-assertz-(q1(1)-true), a-assertz-(q1(A)-(A>1)), a-assertz-(q1(3)-true)]]).
law(seen([q2/1-a, q3/1-b], loaded(assigning_text, ["assigns(T, X) :- setarg(1, T, X). ", "q2(1). ",
    "q3(1). ", "q2(f(X), X) :- true. ", "q2(X) :- assigns(f(a), X)."]), S), S,
    [[a-assertz-(q2(1)-true), b-assertz-(q3(1)-true), a-assertz-(q2(A)-assigns(f(a), A))]]).
law((loaded(assigning_program, [":- dynamic q4/1. ",
     "adds(X) :- T = f(a), setarg(1, T, X), assertz(q4(T)). ", "takes(T) :- retract(q4(T))."]),
     seen([q4/1-a], ( adds(1), adds(Y), takes(f(1)), assertz(q4(Y)) ), S)), S,
    [[a-assertz-(q4(f(1))-true), a-assertz-(q4(f(_))-true), a-retract-(q4(f(1))-true),
     a-assertz-(q4(_)-true)]]).
law((T = f(a, b), seen([p/1-a], ( setarg(1, T, c), assertz(p(T)), setarg(2, T, d), assertz(p(T)),
     retract(p(f(_, d))) ), S)), S,
    [[a-assertz-(p(f(c, b))-true), a-assertz-(p(f(c, d))-true), a-retract-(p(f(c, d))-true)]]).

:- initialization(( check_laws(listeners), halt )).
