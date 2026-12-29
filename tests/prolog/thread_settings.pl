% An idle goal has its own commitment boundary. Its first answer returns
% through the ordinary cleanup and exception machinery.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic closed/0.
:- discontiguous law/3.

law(thread_idle(member(X,[a,b]),long),X,[a]).
law(thread_idle((X=1;X=2),short),X,[1]).
law(thread_idle(fail,short),x,[]).
law(thread_idle(throw(stopped),long),x,throws(stopped)).
law(thread_idle(true,_),x,raises(instantiation_error)).
law(thread_idle(1,short),x,raises(type_error(callable,1))).
law(thread_idle(true,42),x,raises(type_error(atom,42))).
law(thread_idle(garbage_collect,[]),x,[x]).
law(thread_idle(true,other),x,[x]).
law((retractall(closed),thread_idle(setup_call_cleanup(true,member(X,[a,b]),assertz(closed)),long),
     findall(Y,(closed,Y=once),L)),X-L,[a-[once]]).
law((dif(X,no),thread_idle((X=no;X=yes),long)),X,[yes]).
law((member(X,[a,b]), thread_idle(!,short)),X,[a,b]).
law((thread_setconcurrency(N,N),integer(N),N>=0),ok,[ok]).

:- if(current_predicate(thread_affinity/3)).
cpus(L) :- thread_self(Me),thread_affinity(Me,L,L).
original(L) :- cpus(L),L=[_|_],sort(L,L).
read_mask(K) :- cpus(L), thread_send_message(main,mask(K,L)).
join(T) :- thread_join(T,true).
received(K,L) :- thread_get_message(main,mask(K,L),[timeout(4)]).
pin(L,A) :- setup_call_cleanup(thread_affinity(main,L,[A]),cpus([A]),thread_affinity(main,[A],L)).
pair([A,B|_],A,B) :- !.
pair([A],A,A).

law((original(L),thread_affinity(1,L,L),thread_affinity(main,L,L)),ok,[ok]).
law((original(L),L=[A|_],pin(L,A),cpus(L)),ok,[ok]).
law((original(L),pair(L,A,B),sort([B,A],Want),
     setup_call_cleanup(thread_affinity(main,L,[B,A,B]),cpus(Want),thread_affinity(main,Want,L))),
    ok,[ok]).
law(thread_affinity(missing_worker,_,_),x,raises(existence_error(thread,missing_worker))).
law(thread_affinity(_,_,_),x,raises(instantiation_error)).
law(thread_affinity(main,_,[]),x,raises(domain_error(cpu_affinity,[]))).
law(thread_affinity(main,_,[-1]),x,raises(domain_error(not_less_than_zero,-1))).
law(thread_affinity(main,_,[bad]),x,raises(type_error(integer,bad))).
law(thread_affinity(main,_,not_a_list),x,raises(type_error(list,not_a_list))).
law(thread_affinity(main,_,[1|bad]),x,raises(type_error(list,bad))).
law(thread_affinity(main,_,[_]),x,raises(instantiation_error)).
law(thread_affinity(main,_,[0|_]),x,raises(instantiation_error)).
law(thread_affinity(main,[],[]),x,[]).
law(thread_create(true,_,[affinity([])]),x,raises(domain_error(cpu_affinity,[]))).
law(thread_create(true,_,[affinity([bad])]),x,raises(type_error(integer,bad))).
law(thread_create(true,_,[affinity(_)]),x,raises(instantiation_error)).
law((original(L),L=[A|_],thread_create(read_mask(child),T,[affinity([A])]),
     join(T),received(child,[A]),cpus(L)),ok,[ok]).
law((original(L),pair(L,A,B),
     thread_create((read_mask(before),thread_get_message(go),read_mask(after)),T,[affinity([A])]),
     received(before,[A]),thread_affinity(T,[A],[B]),thread_send_message(T,go),
     join(T),received(after,[B]),cpus(L)),ok,[ok]).
law((original(L),pair(L,A,B),
     thread_create((thread_self(I),thread_affinity(I,[A],[B]),read_mask(self),
                    thread_create(read_mask(nested),C,[]),join(C),read_mask(returned)),
                   T,[affinity([A])]),join(T),received(self,[B]),received(nested,[B]),
     received(returned,[B]),cpus(L)),ok,[ok]).
law((original(L),pair(L,A,B),
     thread_create((read_mask(left),thread_get_message(next),read_mask(again)),T,[affinity([A])]),
     received(left,[A]),thread_create(read_mask(right),U,[affinity([B])]),join(U),
     received(right,[B]),thread_send_message(T,next),join(T),received(again,[A]),cpus(L)),ok,[ok]).
:- endif.

:- initialization((check_laws(thread_settings),halt),main).
