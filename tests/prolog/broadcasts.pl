:- use_module(laws).
:- use_module(library(broadcast)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Messages to whom it may concern: who listens, who hears, who answers. */
:- dynamic heard/1.
hear(X) :- assertz(heard(X)).
events(Es) :- findall(E, retract(heard(E)), Es).
fresh :- unlisten(_), retractall(heard(_)).
listeners(Ls) :- findall(l(O, T, G), listening(O, T, G), Ls).
two(1).
two(2).

/* The latest listener hears a message first. */
law(( fresh, listen(a(X), hear(X)), listen(me, a(_), hear(second)), listen(b, hear(b)), broadcast(a(1)),
     broadcast(a(2)), broadcast(c), events(Es) ), Es, [[second, 1, second, 2]]).
law(( fresh, listen(a(X), hear(X)), listen(me, a(Y), (hear(Y), fail)), listeners(Ls) ), Ls,
    [[l(me, a(A), user:(hear(A), fail)), l(user, a(B), user:hear(B))]]).
law(( fresh, broadcast(nobody(listens)), listeners(Ls) ), Ls, [[]]).
law(( fresh, listen(_, hear(any)), listen(m:t, hear(m)), broadcast(m:t), broadcast(t), events(Es) ), Es,
    [[m, any, any]]).

/* Everybody hears a message, whether a goal fails, has several answers or binds something. An error
 * ends it. */
law(( fresh, listen(a, hear(1)), listen(a, fail), listen(a, (two(X), hear(X))), broadcast(a),
     events(Es) ), Es, [[1, 1]]).
law(( fresh, listen(a(X), two(X)), broadcast(a(Y)), events(Es) ), Y-Es, [_-[]]).
law(( fresh, listen(a, hear(1)), listen(a, throw(oops)), listen(a, hear(3)),
     catch(broadcast(a), E, true), events(Es) ), E-Es, [oops-[3]]).
law(( fresh, listen(a, no_such_goal), catch(broadcast(a), error(E, _), true) ), E,
    [existence_error(procedure, no_such_goal/0)]).

/* A request is answered by one after the other. */
law(( fresh, listen(a(X), two(X)), listen(a(3), true), listen(a(_), fail), broadcast_request(a(Y)) ), Y,
    [3, 1, 2]).
law(( fresh, listen(a(X), (two(X), !)), listen(a(X), member(X, [5, 6])),
     findall(Y, broadcast_request(a(Y)), Ys), ( broadcast_request(b) -> R = yes ; R = no ) ), Ys-R,
    [[5, 6, 1]-no]).

/* Who no longer listens. */
law(( fresh, listen(me, a, hear(1)), listen(me, b, hear(2)), listen(you, a, hear(3)), member(G,
     [unlisten(me), unlisten(me, a), unlisten(_, a), unlisten(me, a, hear(1)), unlisten(me, a, hear(2)),
     unlisten(nobody)]), findall(L, ( listen(me, a, hear(1)), listen(me, b, hear(2)),
     listen(you, a, hear(3)), call(G), listening(O, T, H), L = O/T/H ), Ls), msort(Ls, Ms) ), G-Ms,
    [unlisten(me)-[you/a/(user:hear(3))], unlisten(me, a)-[me/b/(user:hear(2)), you/a/(user:hear(3))],
     unlisten(_, a)-[me/b/(user:hear(2))],
     unlisten(me, a, hear(1))-[me/b/(user:hear(2)), you/a/(user:hear(3))],
     unlisten(me, a, hear(2))-[me/a/(user:hear(1)), me/b/(user:hear(2)), you/a/(user:hear(3))],
     unlisten(nobody)-[me/a/(user:hear(1)), me/b/(user:hear(2)), you/a/(user:hear(3))]]).

/* What is there already is not added again. */
law(( fresh, listen(me, a(_), hear(1)), listen(me, b, hear(2)), listen(me, a(_), hear(1)),
     listen(me, a(7), hear(1)), listeners(Ls) ), Ls,
    [[l(me, b, user:hear(2)), l(me, a(_), user:hear(1))]]).

/* A goal belongs to its module, and a listener without a name too. */
law(( fresh, broadcasts_m:listen(a, foo(1)), listen(b, broadcasts_m:foo(2)),
     broadcasts_m:listen(me, c, foo(3)), listeners(Ls) ), Ls,
    [[l(me, c, broadcasts_m:foo(3)), l(broadcasts_m, b, broadcasts_m:foo(2)),
     l(broadcasts_m, a, broadcasts_m:foo(1))]]).

/* Listeners that come and go while a message is on its way. */
law(( fresh, listen(a, (listen(b, hear(b)), broadcast(b))), broadcast(a), broadcast(a), events(Es),
     findall(T, listening(_, T, _), Ts) ), Es-Ts, [[b, b]-[b, a]]).
law(( fresh, listen(q, hear(1)), listen(q, unlisten(_, q)), broadcast(q), broadcast(q),
     findall(T, listening(_, T, _), Ts) ), Ts, [[]]).
law(( fresh, numlist(1, 2000, L), forall(member(I, L), listen(I, a, hear(I))), broadcast(a), events(Es),
     length(Es, N), Es = [E|_] ), N-E, [2000-2000]).
law(( fresh, listen(a, true), member(G, [broadcast(a), broadcast(b), unlisten(x), listen(b, true)]),
     call_cleanup(G, D = yes), D == yes ), x, [x, x, x, x]).

:- initialization(( check_laws(broadcasts), halt )).
