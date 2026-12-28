% The service, a caller waiting to enter it, and its current occupants
% have independent lifetimes. Synchronize on admission, never elapsed work.
:- use_module(laws).
:- use_module(library(thread_pool)).
:- use_module(library(rwlocks)).
:- use_module(library(lists)).
:- multifile thread_pool:create_pool/1.
:- discontiguous law/3.

event(X) :- thread_send_message(main, X).
receive(X) :- thread_get_message(main, X, [timeout(3)]).
until(Goal) :-
    get_time(Start), repeat,
    ( call(Goal) -> !
    ; get_time(Now), Now-Start < 3 -> sleep(0.001), fail
    ; !, fail
    ).
join(T) :- thread_join(T, true).
release(T) :- thread_send_message(T, go), join(T).

% Concurrent readers can enter a read section. A waiting writer bars
% ordinary readers but admits a reader with an explicit higher priority.
law(with_rwlock(g, member(X,[a,b]), read), X, [a]).
law(with_rwlock(g, true, bad), x, raises(type_error(rwlock_mode,bad))).
law(with_rwlock(1, true, read), x, raises(type_error(atom,1))).
law(with_rwlock(g, with_rwlock(g, true, read), read), x, [x]).
law(with_rwlock(g, with_rwlock(g, true, read, [timeout(0.01)]), write),
    x, throws(time_limit_exceeded(rwlock))).
law(with_rwlock(g, with_rwlock(g, true, write, [deadline(1)]), read),
    x, throws(time_limit_exceeded(rwlock))).
law(( \+ with_rwlock(g,fail,write),
      catch(with_rwlock(g,throw(stopped),read),stopped,true),
      with_rwlock(g,true,write,[timeout(0)]) ), x, [x]).

waiting(Key) :- rwlocks:waiting(Key,_,_,_).
writer(Key) :- with_rwlock(Key,(event(in_write),thread_get_message(go)),write).
priority(W) :-
    thread_create(writer(p), W, []), until(waiting(p)),
    with_rwlock(p, true, read(300), [timeout(0.1)]),
    catch((with_rwlock(p, true, read, [timeout(0.01)]), fail), time_limit_exceeded(rwlock), true),
    with_rwlock(other, true, write).
law(( with_rwlock(p, priority(W), read), receive(in_write), release(W),
      with_rwlock(p,true,write,[timeout(0)]) ), x, [x]).

cancel_writer :-
    thread_create(writer(c), W, []), until(waiting(c)),
    thread_signal(W, throw(stop)), thread_join(W, exception(stop)),
    with_rwlock(c, true, read, [timeout(0.1)]).
law(with_rwlock(c, cancel_writer, read), x, [x]).
law(( thread_create(writer(s), W, []), receive(in_write),
      thread_signal(W, throw(stop)), thread_join(W, exception(stop)),
      with_rwlock(s, true, write, [timeout(0.1)]) ), x, [x]).

law(( thread_create(thread_get_message(go), T, []),
      current_blob(T, thread), once((current_blob(A, thread), A == T)),
      release(T), current_blob(T, thread) ), x, [x]).
law(( message_queue_create(Q), once((current_blob(B,message_queue), B == Q)),
      message_queue_destroy(Q), current_blob(Q,message_queue) ), x, [x]).
law(( mutex_create(M), once((current_blob(B,mutex), B == M)),
      mutex_destroy(M), current_blob(M,mutex) ), x, [x]).
law(current_blob([],T), T, [reserved_symbol]).
law(current_blob(3,_), x, []).
law(current_blob(_,2), x, raises(type_error(atom,2))).

thread_pool:create_pool(automatic) :- thread_pool_create(automatic,1,[]).
pooled(Size, Options, Goal) :-
    setup_call_cleanup(thread_pool_create(p,Size,Options), once(Goal), thread_pool_destroy(p)).
hold(T) :- thread_create_in_pool(p,thread_get_message(go),T,[]).
state(N,F) :-
    thread_pool_property(p, running(N)), thread_pool_property(p, members(M)),
    length(M,N), thread_pool_property(p, free(F)).
law(thread_pool_property(missing,_), x, []).
law(thread_pool_destroy(missing), x, raises(existence_error(thread_pool,missing))).
law(thread_create_in_pool(missing,true,_,[]), x, raises(existence_error(thread_pool,missing))).
law(pooled(1,[],thread_pool_create(p,1,[])), x, raises(permission_error(create,thread_pool,p))).
law(( thread_create_in_pool(automatic,true,T,[]), join(T),
      current_thread_pool(automatic), thread_pool_destroy(automatic) ), x, [x]).
law(pooled(3,[backlog(2)],findall(P,thread_pool_property(p,P),Ps)), Ps,
    [[options([backlog(2)]),backlog(0),free(3),size(3),running(0),members([])]]).
law(pooled(1,[detached(true)],
           (thread_create_in_pool(p,true,T,[detached(false)]),join(T),state(0,1))), x, [x]).
law(pooled(2,[],(hold(X),hold(Y),thread_pool_property(p,members([Y,X])),state(2,0),
                 release(X),state(1,1),release(Y),state(0,2))), x, [x]).
law(pooled(1,[backlog(0)],setup_call_cleanup(hold(T),hold(_),release(T))),
    x, raises(resource_error(threads_in_pool(p)))).
law(pooled(1,[],setup_call_cleanup(hold(T),thread_create_in_pool(p,true,_,[wait(false)]),
                                   release(T))), x, raises(resource_error(threads_in_pool(p)))).
law(pooled(1,[],(thread_create_in_pool(p,fail,A,[]),thread_join(A,false),
                 thread_create_in_pool(p,throw(ball),B,[]),thread_join(B,exception(ball)),
                 thread_create_in_pool(p,thread_exit(exit),C,[]),thread_join(C,exited(exit)),
                 state(0,1))), x, [x]).
notice(Tag) :- thread_pool_property(p,free(N)), event(Tag-N).
law(pooled(1,[],(thread_create_in_pool(p,thread_at_exit(notice(inner)),T,[at_exit(notice(outer))]),
                 join(T), receive(A), receive(B))), A-B, [inner-0-(outer-1)]).

enqueue(X) :- thread_create_in_pool(p,event(X),T,[]), join(T).
queue(X,T,N) :- thread_create(enqueue(X),T,[]),until(thread_pool_property(p,backlog(N))).
fifo(A,B) :-
    hold(T), queue(first,X,1), queue(second,Y,2),
    catch((hold(_), fail),error(resource_error(threads_in_pool(p)),_),true),
    release(T), receive(A), receive(B), join(X), join(Y), state(0,1).
law(pooled(1,[backlog(2)],fifo(A,B)), A-B, [first-second]).

% No exit from an earlier declaration and no refused or cancelled
% creation may change the new pool's capacity.
law(( pooled(1,[],hold(T)), pooled(1,[], (release(T),state(N,F))) ), N-F, [0-1]).
law(pooled(1,[],( thread_create(thread_get_message(go),T,[alias(taken)]),
                 catch(thread_create_in_pool(p,true,_,[alias(taken)]),_,true),
                 release(T),state(N,F) )), N-F, [0-1]).
law(pooled(1,[],( hold(T),queue(cancelled,W,1),thread_signal(W,throw(stop)),
                 thread_join(W,exception(stop)),thread_pool_property(p,backlog(0)),
                 release(T),state(0,1) )), x, [x]).
law(( pooled(1,[],(hold(T),queue(closed,W,1))), release(T),
      thread_join(W,exception(error(existence_error(thread_pool,p),_))) ), x, [x]).
law(pooled(1,[],( thread_create_in_pool(p,thread_at_exit(fail),T,[]),
                 join(T),state(N,F) )), N-F, [0-1]).

:- initialization((check_laws(capacity),halt),main).
