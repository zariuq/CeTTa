% Scope belongs to a private table. A shared table has one publication
% and one logical handle even when different executions take turns.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(wfs)).
:- use_module(library(aggregate)).
:- use_module(library(apply)).
:- discontiguous law/3.
:- dynamic activity/1, hold/0, noise/0.
:- dynamic fact/1 as incremental.
:- table together/1 as shared.
:- table separate/1.
:- table derived/1 as (shared,incremental).
:- table pending/1 as shared.
:- table inner/1.
:- table blocked/1 as shared.
:- table unrelated/1 as shared.
:- table side/2 as shared.
:- table left/1 as shared.
:- table right/1 as shared.
:- table string//0.

together(X) :- assertz(activity(together)), member(X,[a,b]).
separate(X) :- assertz(activity(separate)), member(X,[a,b]).
derived(X) :- assertz(activity(derived)), fact(X).
pending(X) :- assertz(activity(pending)),inner(X).
inner(a) :- undefined.
blocked(yes) :- assertz(activity(blocked)),
    ( hold -> thread_send_message(main,producing),thread_get_message(go) ; true ).
unrelated(ok) :- assertz(activity(unrelated)).
side(Key,X) :- assertz(activity(Key)),sleep(0.01),member(X,[a,b]).
string --> string,"a".
string --> [].
work(N,Work) :-
    abolish_all_tables,length(L,N),maplist(=(0'a),L),statistics(inferences,A),
    aggregate_all(count,phrase(string,L,_),C),statistics(inferences,B),C=:=N+1,Work is B-A.
disturbed(Goal) :-
    thread_create(forall(repeat,(assertz(noise),retract(noise))),T,[]),
    call_cleanup(Goal,(thread_signal(T,throw(stop)),thread_join(T,_))).
left(X) :- sleep(0.01),right(Y),Y<3,X is Y+1.
left(0).
right(X) :- sleep(0.01),left(Y),Y<3,X is Y+1.
right(0).

start :- abolish_all_tables,retractall(activity(_)),retractall(hold),retractall(fact(_)).
events(L) :- findall(X,retract(activity(X)),L).
sorted(X,G,L) :- findall(X,G,Xs),msort(Xs,L).
worker(G) :- thread_create(G,T,[]),thread_join(T,true).
both(G,H) :- thread_create(G,T,[]),thread_create(H,U,[]),thread_join(T,true),thread_join(U,true).
owner(T) :- assertz(hold),thread_create(blocked(yes),T,[]),
            thread_get_message(main,producing,[timeout(4)]).
await(U) :- thread_create((thread_send_message(main,asking),blocked(yes)),U,[]),
            thread_get_message(main,asking,[timeout(4)]),sleep(0.01).

law((start,sorted(X,together(X),[a,b]),worker(sorted(Y,together(Y),[a,b])),events(E)),
    E,[[together]]).
law((start,worker(sorted(X,together(X),[a,b])),current_table(together(_),_),
     sorted(Y,together(Y),[a,b]),events(E)),E,[[together]]).
law((start,worker(sorted(X,separate(X),[a,b])),\+current_table(separate(_),_),
     sorted(Y,separate(Y),[a,b]),events(E)),E,[[separate,separate]]).
law((start,sorted(X,together(X),_),current_table(together(_),Id),
     worker(current_table(together(_),Id)),events(E)),E,[[together]]).
law((start,sorted(X,together(X),_),worker(abolish_private_tables),
     current_table(together(_),_),worker(abolish_shared_tables),
     \+current_table(together(_),_),sorted(Y,together(Y),[a,b]),events(E)),E,[[together,together]]).
law((start,sorted(X,together(X),_),worker(abolish_all_tables),\+current_table(together(_),_)),yes,[yes]).
law((start,sorted(X,together(X),_),engine_create(Y,together(Y),H),engine_next(H,_),
     engine_destroy(H),events(E)),E,[[together]]).
law((start,engine_create(Y,together(Y),H),engine_next(H,_),engine_destroy(H),
     current_table(together(_),_),sorted(X,together(X),[a,b]),events(E)),E,[[together]]).
law((start,both(sorted(X,side(k,X),[a,b]),sorted(Y,side(k,Y),[a,b])),
     sorted(Z,side(k,Z),[a,b]),events(E)),E,[[k]]).
law((start,both(sorted(X,side(k,X),[a,b]),sorted(Y,side(l,Y),[a,b])),
     events(E),msort(E,S)),S,[[k,l]]).
law((start,worker((call_delays(pending(_),D),D\==true)),
     garbage_collect,call_delays(pending(X),R),R\==true,events(E)),X-E,[a-[pending]]).
law((start,assertz(fact(a)),sorted(X,derived(X),[a]),worker(sorted(Y,derived(Y),[a])),
     assertz(fact(b)),worker(sorted(Z,derived(Z),[a,b])),sorted(W,derived(W),[a,b]),
     events(E)),E,[[derived,derived]]).
law((start,assertz(fact(a)),sorted(X,derived(X),[a]),
     snapshot((assertz(fact(b)),sorted(Y,derived(Y),[a,b]),
               worker((sorted(P,fact(P),[a]),sorted(Q,derived(Q),[a]))))),
     sorted(Z,derived(Z),[a])),ok,[ok]).
law((start,assertz(fact(a)),sorted(X,derived(X),[a]),
     transaction((worker(assertz(fact(b))),sorted(Y,derived(Y),[a]))),
     sorted(Z,derived(Z),[a,b])),ok,[ok]).
law((start,assertz(fact(a)),worker(sorted(X,derived(X),[a])),
     transaction((assertz(fact(b)),sorted(Y,derived(Y),[a,b]),
                  worker(sorted(P,derived(P),[a])))),
     worker(sorted(Q,derived(Q),[a,b]))),ok,[ok]).
law((start,owner(T),await(U),worker(unrelated(ok)),thread_send_message(T,go),
     thread_join(T,true),thread_join(U,true),events(E)),E,[[blocked,unrelated]]).
law((start,owner(T),await(U),retractall(hold),thread_signal(T,throw(stopped)),
     thread_join(T,exception(stopped)),thread_join(U,true),blocked(yes),events(E)),E,[[blocked,blocked]]).
law((start,owner(T),await(U),thread_signal(U,throw(stopped)),
     thread_join(U,exception(stopped)),thread_send_message(T,go),
     thread_join(T,true),blocked(yes),events(E)),E,[[blocked]]).
law((start,both(sorted(X,left(X),[0,1,2,3]),sorted(Y,right(Y),[0,1,2,3])),
     sorted(L,left(L),[0,1,2,3]),sorted(R,right(R),[0,1,2,3])),yes,[yes]).

% Nothing is computed again because another thread changes what the table does not read, or
% because a goal waits for a variable that the table does not have.
law((work(60,A),disturbed(work(60,B)),B<4*A),ok,[ok]).
law((work(60,A),freeze(X,true),work(60,B),X=1,B<4*A),ok,[ok]).

:- initialization((check_laws(shared_tables),halt),main).
