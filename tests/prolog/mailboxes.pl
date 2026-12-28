:- use_module(laws).
:- use_module(library(thread)).
:- use_module(library(time)).
:- use_module(library(lists)).
:- discontiguous law/3.

try_get(Q, Term) :- thread_get_message(Q, Term, [timeout(0)]).
drain(Q, Items) :-
    ( try_get(Q,X) -> Items=[X|Xs], drain(Q,Xs) ; Items=[] ).
fresh(Q) :- message_queue_create(Q).
waiting(Q) :- repeat, message_queue_property(Q,waiting(N)), N>0, !.

law(( thread_self(Me), \+ is_message_queue(Me), thread_send_message(Me,ping(0)),
      thread_peek_message(ping(X)), thread_get_message(ping(Y)),
      \+ thread_peek_message(_) ), Me-X-Y, [main-0-0]).
law(message_queue_destroy(main), x, raises(permission_error(destroy,message_queue,main))).
law(( message_queue_property(main,alias(Name)), var(Name),
      \+ message_queue_property(main,alias(main)) ), x, [x]).
law(message_queue_create(main), x, raises(permission_error(create,message_queue,main))).
law(( fresh(Q), blob(Q,Kind), is_message_queue(Q), message_queue_property(Q,size(N)),
      message_queue_destroy(Q), blob(Q,Kind), \+ is_message_queue(Q) ), Kind-N,
    [message_queue-0]).
law(( message_queue_create(mq_a), message_queue_property(mq_a,alias(Name)),
      catch(message_queue_create(mq_a),error(E,_),true), message_queue_destroy(mq_a) ), Name-E,
    [mq_a-permission_error(create,message_queue,mq_a)]).
law(( message_queue_create(Q,[alias(mq_b),max_size(2)]),
      findall(P,message_queue_property(Q,P),L), message_queue_destroy(Q) ), Q-L,
    [mq_b-[alias(mq_b),size(0),max_size(2)]]).
law(( message_queue_create(mq_c), message_queue_create(mq_d),
      findall(A,(message_queue_property(A,size(_)),memberchk(A,[mq_c,mq_d])),Names),
      sort(Names,L), message_queue_destroy(mq_c), message_queue_destroy(mq_d) ), L, [[mq_c,mq_d]]).
law(( fresh(Q),message_queue_set(Q,max_size(2)),message_queue_property(Q,max_size(N)),
      message_queue_set(Q,max_size(0)), \+ message_queue_property(Q,max_size(_)),
      \+ message_queue_property(Q,waiting(_)) ), N, [2]).
law(is_message_queue(_), x, []).
law(is_message_queue(bad(1)), x, []).
law(message_queue_create(_, [alias(1)]), x, raises(type_error(atom,1))).
law(message_queue_create(_, [max_size(-1)]), x, raises(domain_error(not_less_than_zero,-1))).
law(message_queue_create(_, [max_size(two)]), x, raises(type_error(integer,two))).
law(message_queue_create(one, [alias(two)]), x, raises(type_error(variable,one))).
law(message_queue_property(_,bad), x, raises(domain_error(message_queue_property,bad))).
law(message_queue_destroy(_), x, raises(instantiation_error)).
law(message_queue_destroy(mq_unknown), x, raises(existence_error(message_queue,mq_unknown))).
law(thread_peek_message(unknown(1),_), x, raises(type_error(message_queue,unknown(1)))).
law(thread_send_message(mq_unknown,x), x, raises(existence_error(message_queue,mq_unknown))).
law(try_get(mq_unknown,x), x, raises(existence_error(message_queue,mq_unknown))).

% Duplicates are separate occurrences. Unsuccessful trials preserve the
% order of every message they pass over.
law(( fresh(Q), thread_send_message(Q,a(1)), thread_send_message(Q,b(2)),
      thread_send_message(Q,a(1)), thread_peek_message(Q,b(B)), try_get(Q,b(B)),
      \+ try_get(Q,c(_)), thread_send_message(Q,b(3)), drain(Q,L) ), B-L,
    [2-[a(1),a(1),b(3)]]).
law(( fresh(Q), thread_send_message(Q,one), thread_send_message(Q,two),
      ( try_get(Q,one), fail ; true ), try_get(Q,X) ), X, [two]).
% A flexible message can precede a later exact match. Peeking never
% specializes the stored message. Reused storage has a new position.
law(( fresh(Q), thread_send_message(Q,first), thread_send_message(Q,second),
      thread_send_message(Q,X), thread_send_message(Q,exact),
      thread_peek_message(Q,missing), thread_peek_message(Q,missing),
      try_get(Q,exact), var(X), thread_send_message(Q,later), drain(Q,L) ), L,
    [[first,second,exact,later]]).
law(( fresh(Q), thread_send_message(Q,z), thread_send_message(Q,a),
      thread_send_message(Q,a), thread_send_message(Q,a),
      \+ try_get(Q,missing), thread_send_message(Q,_), thread_send_message(Q,z),
      try_get(Q,z), try_get(Q,z), drain(Q,L) ), L, [[a,a,a,z]]).
law(( fresh(Q), thread_send_message(Q,f(X,X)), thread_peek_message(Q,f(A,B)),
      try_get(Q,f(C,D)), A==B, C==D, X\==A, X\==C, A\==C ), x, [x]).
law(( fresh(Q), X=node(X), thread_send_message(Q,X), garbage_collect,
      try_get(Q,R), cyclic_term(R), R=node(R) ), x, [x]).
law(( fresh(Q), thread_send_message(Q,Q), garbage_collect, try_get(Q,Copy),
      Copy==Q, is_message_queue(Copy) ), x, [x]).
% The second handle now survives only in a message. The two references
% in that message denote a single queue, even after another collection.
law(( fresh(Q), ( fresh(R), thread_send_message(Q,pair(R,R)),
                    thread_send_message(R,Q), fail ; true ),
      garbage_collect, try_get(Q,pair(A,B)), A==B, garbage_collect,
      try_get(A,C), C==Q, message_queue_destroy(A), message_queue_destroy(Q) ), x, [x]).
law(( message_queue_create(mq_parent),
      ( fresh(R), thread_send_message(R,live), thread_send_message(mq_parent,R), fail ; true ),
      garbage_collect, try_get(mq_parent,Q), try_get(Q,V), message_queue_destroy(mq_parent) ),
    V, [live]).
law(( fresh(Q), dif(X,banned), thread_send_message(Q,X), \+ try_get(Q,banned),
      try_get(Q,allowed), var(X) ), x, [x]).
law(( fresh(Q), thread_send_message(Q,1), thread_send_message(Q,2),
      freeze(X,X>1), try_get(Q,X), drain(Q,L) ), X-L, [2-[1]]).
law(( fresh(Q), thread_send_message(Q,1), thread_send_message(Q,2),
      freeze(X,X>1), \+ thread_peek_message(Q,X), drain(Q,L) ), L, [[1,2]]).
law(( fresh(Q), thread_send_message(Q,term), freeze(X,throw(ball)),
      catch(try_get(Q,X),B,true), drain(Q,L) ), B-L, [ball-[term]]).

law(( fresh(Q), thread_send_message(Q,a), \+ thread_get_message(Q,_,[timeout(-1)]),
      \+ thread_get_message(Q,_,[deadline(1)]), \+ thread_send_message(Q,b,[timeout(-1)]),
      drain(Q,L) ), L, [[a]]).
law(( fresh(Q), thread_get_message(Q,_,[timeout(0.001)]) ), x, []).
law(( fresh(Q), thread_get_message(Q,_,[timeout(no)]) ), x, raises(type_error(float,no))).
law(( fresh(Q), thread_get_message(Q,_,[timeout(0),signals(no)]) ), x,
    raises(domain_error(signal_option,no))).
law(( message_queue_create(Q,[max_size(1)]), thread_send_message(Q,a,[timeout(0)]),
      \+ thread_send_message(Q,b,[timeout(0)]), message_queue_set(Q,max_size(2)),
      thread_send_message(Q,b,[timeout(0)]), drain(Q,L) ), L, [[a,b]]).

% A notification permits a new read. Only a successful match takes a row.
law(( fresh(Q), first_solution(X,[thread_get_message(Q,go(X)),
          (thread_send_message(Q,stay),thread_send_message(Q,go(yes)),fail)],
          [on_fail(continue)]), drain(Q,L) ), X-L, [yes-[stay]]).
law(( fresh(Q), first_solution(X,[first_solution(X,[thread_get_message(Q,X)],[]),
          (waiting(Q),thread_send_message(Q,ok),fail)], [on_fail(continue)]) ), X, [ok]).
law(( message_queue_create(Q,[max_size(1)]), thread_send_message(Q,a),
      first_solution(X,[(thread_send_message(Q,b),X=sent),
          (thread_get_message(Q,a),fail)], [on_fail(continue)]), drain(Q,L) ), X-L, [sent-[b]]).
law(( fresh(Q), first_solution(X,[thread_get_message(Q,X),X=other],[]),
      thread_send_message(Q,a), try_get(Q,Y), \+ message_queue_property(Q,waiting(_)) ), X-Y, [other-a]).
law(( fresh(Q), first_solution(X,[(thread_get_message(Q,a),X=left),
          (thread_get_message(Q,b),X=right),(thread_send_message(Q,b),fail)],
          [on_fail(continue)]), \+ message_queue_property(Q,waiting(_)) ), X, [right]).
law(( fresh(Q), findall(Role-Value,
      concurrent_and(member(Role,[reader,writer]),
                     (Role==reader -> thread_get_message(Q,Value)
                     ; thread_send_message(Q,p), Value=done), [threads(2)]), R),
      msort(R, Sorted) ), Sorted, [[reader-p,writer-done]]).
law(( fresh(Q), call_with_time_limit(0.02,thread_get_message(Q,_,[timeout(1)])) ), x,
    throws(time_limit_exceeded)).

:- initialization(( check_laws(mailboxes), halt ), main).
