:- use_module(laws).
:- use_module(library(thread)).
:- use_module(library(time)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(yall)).
:- discontiguous law/3.

/* Independent goals with known answers. */
p(1, a).
p(1, b).
p(2, c).
twice(X, Y) :- Y is X*2.
result(Goal, Result, Shown) :-
    (   catch(Goal, E0, true)
    ->  ( var(E0) -> Shown = Result ; E0 = error(E, _) -> Shown = E ; Shown = E0 )
    ;   Shown = no
    ).

/* All goals have to have an answer, and one is taken of each. */
law(( member(N, [1, 2, 5]), findall(X-Y-Z, concurrent(N, [p(1, X), p(2, Y), member(Z, [u, v])], []),
     L) ), N-L, [1-[a-c-u], 2-[a-c-u], 5-[a-c-u]]).
law(( member(Gs, [[], [true, fail], [true, throw(oops)], [X = 1, X = 2], [X = 1, X = 1],
     [atom_length(_, _), true]]), result(concurrent(2, Gs, []), yes, R) ), R,
    [yes, no, oops, no, yes, instantiation_error]).
law(( member(N-Gs, [0-[true], a-[true], 1.5-[true], 2-foo, 2-_, 2-[true|_], 2-[true, _], 2-[true, 1]]),
     result(concurrent(N, Gs, []), yes, R) ), R,
    [type_error(positive_integer, 0), type_error(positive_integer, a),
     type_error(positive_integer, 1.5), type_error(list(callable), foo), instantiation_error,
     instantiation_error, instantiation_error, type_error(callable, 1)]).
law(( concurrent(2, [length(L, 2), numlist(1, 3, M), copy_term(f(A, B, A), F)], []) ), f(L, M, F, A, B),
    [f([_, _], [1, 2, 3], f(A, _, A), _, _)]).

law(( concurrent_maplist(twice, [1, 2, 3], Ys), concurrent_maplist(succ, Zs, [1, 2]),
     concurrent_maplist(plus, [1, 2], [3, 4], Us),
     concurrent_maplist([X, Y]>>( Y = X-X ), [a, b], Vs) ), [Ys, Zs, Us, Vs],
    [[[2, 4, 6], [0, 1], [4, 6], [a-a, b-b]]]).
law(( member(G-R0, [concurrent_maplist(p, [1, 2], L)-L, concurrent_maplist(p, [1], L)-L,
     concurrent_maplist(p, [1, 3], L)-L, concurrent_maplist(atom, [a, b])-yes,
     concurrent_maplist(atom, [a, 1])-yes, concurrent_maplist(atom, [])-yes,
     concurrent_maplist(p, L, [])-L, concurrent_maplist(p, [1, 2], [_])-yes,
     concurrent_maplist(plus, [1, 2], [3], _)-yes, concurrent_maplist(p, [1, 2|T], [_, _])-T]),
     findall(R0, G, Rs) ), Rs, [[[a, c]], [[a]], [], [yes], [], [yes], [[]], [], [], [[]]]).
law(( member(G, [concurrent_maplist(succ, [1, a, 3], _), concurrent_maplist(atom, foo),
     concurrent_maplist(p, foo, _), concurrent_maplist(_, [1, 2]), concurrent_maplist(1, [1, 2]),
     concurrent_maplist([X]>>throw(X), [e, e])]), result(G, yes, R) ), R,
    [type_error(integer, a), type_error(list, foo), no, instantiation_error, type_error(callable, 1),
     e]).
law(( numlist(1, 20000, L), concurrent_maplist(succ, L, M), last(M, X), sum_list(M, S) ), X-S,
    [20001-200030000]).

% Pending results do not affect the inputs of jobs yet to be issued.
law(( concurrent(2,[X=1,var(X),true,var(X)],[]), X==1 ), x, [x]).
law(( concurrent(2,[X=1, X=2],[]) ), x, []).
law(( concurrent(2,[dif(X,a),dif(X,b)],[]), \+X=a, \+X=b, X=c ), X,[c]).
law(( concurrent(2,[X=f(Y,Y),A=g(B,B)],[]), X=f(C,D), A=g(E,F),
      C==D, E==F, C\==E ), x,[x]).
law(( concurrent(2,[nb_setval(in_pool,42),thread_self(T)],[]),
      T\==main, \+nb_current(in_pool,_), \+is_thread(T) ), x,[x]).
law(( concurrent(1,[thread_self(Me)],[]), thread_self(Me) ), x,[x]).
law(concurrent(2,[true,true],[stack_limit(bad)]),x,raises(type_error(integer,bad))).
law(concurrent(2,[(repeat,fail),fail],[]), x, []).
law(( retractall(report(_)), \+concurrent(2,[busy,(started,fail)],[]),
      findall(R,report(R),Rs) ), Rs, [[start,close]]).
law(( engine_create(X,concurrent(2,[X=a,true],[]),H),
      engine_next(H,Y),engine_destroy(H) ), Y,[a]).
% A restriction can be introduced on either side of the handoff.
law(( concurrent_and(dif(X,ban),true,[threads(2)]), \+ X=ban, X=ok ), X,[ok]).
law(( concurrent_and(true,dif(X,ban),[threads(2)]), \+ X=ban, X=ok ), X,[ok]).
law(( retractall(report(_)), dif(X,ban),
      \+ concurrent_and(X=ban,assertz(report(invalid)),[threads(2)]),
      findall(A,report(A),Seen) ), Seen,[[]]).
law(( call_delays(first_solution(X,[(undefined,X=ok)],[]),D) ), X-D,[ok-true]).
law(( call_delays(concurrent_and(undefined,X=ok,[threads(2)]),D) ), X-D,[ok-true]).
% A captured goal belongs to each execution that receives the variable.
% A worker first accepts the generator's substitution, then runs the test.
law(( retractall(report(_)), freeze(X,assertz(report(wake))),
      concurrent_and((X=go,assertz(report(generated))),assertz(report(tested)),[threads(2)]),
      findall(A,report(A),Seen) ), Seen,[[wake,generated,wake,tested,wake]]).
law(( retractall(report(_)), freeze(X,assertz(report(wake))),
      concurrent_and(true,X=go,[threads(2)]),findall(A,report(A),Seen) ), Seen,[[wake,wake]]).

% The caller keeps input order even if a later assignment finishes first.
delay_first(first, a) :- sleep(0.01).
delay_first(second, b).
delay_first(third, c).
law(concurrent_maplist(delay_first, [first,second,third], L), L, [[a,b,c]]).
who(_, T) :- thread_self(T).
law(( current_prolog_flag(cpu_count,N),
      ( N>1 -> concurrent_maplist(who,[a,b],[A,B]), A\==main, B\==main ; true ),
      concurrent_maplist(who,[a],[main]) ),x,[x]).

/* The first solver that has an answer gives it. */
law(( member(Gs, [[X = 1], [p(1, X)], [Y = 1], [fail], [throw(oops)], []]),
     result(first_solution(X, Gs, []), X-Y, R) ), R, [1-_, a-_, _-_, no, oops, no]).
law(( member(Gs-Os, [[fail, p(1, X)]-[on_fail(continue)], [throw(oops), p(2, X)]-[on_error(continue)],
     [throw(oops), fail, p(2, X)]-[on_error(continue), on_fail(continue)],
     [fail, fail]-[on_fail(continue)], [throw(oops)]-[on_error(stop)]]),
     result(first_solution(X, Gs, Os), X, R) ), R, [a, c, c, no, oops]).
law(( first_solution(f(X, Y), [( X = 1, Y = g(_) )], []) ), f(X, Y), [f(1, g(_))]).

% Let one solver enter its cleanup scope before a different one reports.
:- dynamic report/1.
started :- repeat, report(start), !.
busy :- setup_call_cleanup(assertz(report(start)), (repeat, fail), assertz(report(close))).
nested(X) :- first_solution(X, [(repeat, fail), X=ok], []).
law(first_solution(X, [(repeat, fail), X=ok], []), X, [ok]).
law(first_solution(X, [nested(X)], []), X, [ok]).
law(( retractall(report(_)), first_solution(X, [busy, (started, X=ok)], []),
      findall(R, report(R), Rs) ), X-Rs, [ok-[start,close]]).
law(( retractall(report(_)),
      catch(first_solution(_, [busy, (started, throw(ball))], []), E, true),
      findall(R, report(R), Rs) ), E-Rs, [ball-[start,close]]).
law(first_solution(X, [(sleep(2),X=late),(sleep(0.001),X=early)], []), X, [early]).
law(first_solution(_, [call_with_time_limit(0.01, sleep(2))], []), x,
    throws(time_limit_exceeded)).
law(( first_solution(X, [X=f(Y,Y)], []), X=f(A,B), A==B, A\==Y ), x, [x]).
law(( first_solution(X, [X=f(X)], []), cyclic_term(X) ), x, [x]).
law(( first_solution(X, [dif(X,b)], []), ( X=b -> Kind=wrong ; Kind=ok ) ), Kind, [ok]).
law(( dif(X,b), first_solution(X, [X=b,X=a], [on_fail(continue)]) ), X, [a]).
law(( retractall(report(_)), first_solution(X, [freeze(X,assertz(report(ready)))], []),
      \+ report(_), X=go, findall(R,report(R),Rs) ), Rs, [[ready]]).
law(( first_solution(X, [ (nb_setval(trial,inside), X=ok) ], []),
      \+ nb_current(trial,_) ), X, [ok]).

/* A goal for the thread main. */
law(( member(G-R0, [call_in_thread(main, p(1, X))-X, call_in_thread(main, p(2, X), [])-X,
     call_in_thread(main, fail)-yes, call_in_thread(main, throw(oops))-yes, call_in_thread(main, _)-yes,
     call_in_thread(_, true)-yes, call_in_thread(no_such_thread, true)-yes,
     call_in_thread(1.5, true)-yes]), result(findall(R0, G, Rs), Rs, R) ), R,
    [[a], [c], [], oops, instantiation_error, instantiation_error,
     existence_error(thread, no_such_thread), type_error(thread, 1.5)]).

law(( member(G, [concurrent(2, [p(1, _), true], []), concurrent_maplist(p, [1, 2], _),
     concurrent_maplist(p, [1], _), first_solution(X, [p(1, X)], []), call_in_thread(main, p(1, _))]),
     call_cleanup(G, D = yes), D == yes ), x, [x, x, x, x, x]).
law(( findall(X-Y, concurrent_and(member(X, [1, 2, 3]), twice(X, Y)), L0), msort(L0, L) ), L,
    [[1-2, 2-4, 3-6]]).
law(( member(G, [concurrent_forall(member(X, [1, 2]), X > 0), concurrent_forall(fail, true),
     concurrent_forall(member(X, [1, 2]), X > 0, [threads(2)])]), ( G -> R = yes ; R = no ) ), R,
    [yes, yes, yes]).
law(( member(H, [concurrent(_, _, _), concurrent_maplist(_, _), concurrent_maplist(_, _, _),
     concurrent_maplist(_, _, _, _), first_solution(_, _, _), call_in_thread(_, _),
     call_in_thread(_, _, _), concurrent_and(_, _), concurrent_and(_, _, _), concurrent_forall(_, _),
     concurrent_forall(_, _, _)]), predicate_property(H, meta_predicate(M)) ), M,
    [concurrent(+, :, +), concurrent_maplist(1, +), concurrent_maplist(2, ?, ?),
     concurrent_maplist(3, ?, ?, ?), first_solution(-, :, +), call_in_thread(+, 0),
     call_in_thread(+, 0, :), concurrent_and(0, 0), concurrent_and(0, 0, +), concurrent_forall(0, 0),
     concurrent_forall(0, 0, +)]).

% The requested goal sees the target's private state and returns a
% fresh answer with any conditions. The reply never uses our own inbox.
:- thread_local local_note/1.
accept_calls :-
    assertz(local_note(target)), thread_send_message(main,accepting), thread_get_message(end).
with_target(T, Ask) :-
    setup_call_cleanup(thread_create(accept_calls,T),
        (thread_get_message(accepting),call(Ask)),
        (thread_send_message(T,end),thread_join(T))).
law(( with_target(T,call_in_thread(T,(thread_self(Who),local_note(X)))),
      Who == T, \+ local_note(_) ), X, [target]).
law(with_target(T,call_in_thread(T,p(1,X))), X,[a]).
law(with_target(T,call_in_thread(T,fail)), x, []).
law(with_target(T,call_in_thread(T,throw(oops))), x, throws(oops)).
law(( with_target(T,call_in_thread(T,dif(X,no))), \+X=no, X=yes ), X,[yes]).
law(( with_target(T,call_in_thread(T,X=f(X))), cyclic_term(X) ),x,[x]).
law(( with_target(T,call_in_thread(T,(garbage_collect,local_note(X)),[timeout(3)])) ),X,[target]).
law(( thread_create(call_in_thread(main,thread_send_message(main,reply)),T),
      thread_join(T,true),thread_get_message(reply) ), x,[x]).
law(with_target(T,call_in_thread(T,sleep(0.1),[timeout(0.01)])),x,throws(time_limit_exceeded)).
law(with_target(T,call_in_thread(T,sleep(0.1),[timeout(0.01),on_timeout(X=late)])),X,[late]).

/* What each thread begins with runs now in this one. (No goal after these can use another one.) */
law(( thread_initialization(nb_setval(begun, yes)), nb_getval(begun, X) ), X, [yes]).
law(( member(G, [p(1, X), fail, throw(oops), _, 1]),
     result(findall(X, thread_initialization(G), Xs), Xs, R) ), R,
    [[a], [], oops, instantiation_error, type_error(callable, 1)]).

:- initialization(( check_laws(concurrent_goals), halt ), main).
