:- use_module(laws).
:- use_module(library(threadutil)).
:- use_module(library(statistics)).
:- use_module(library(lists)).
:- discontiguous law/3.

law((thread_has_console,thread_self(main)),ok,[ok]).
law(thread_alias(_),no,raises(instantiation_error)).
law(thread_alias(new_name),no,raises(permission_error('re-alias',thread,main))).
law(set_thread(main,alias(3)),no,raises(type_error(atom,3))).
law(set_thread(main,debug(yes)),no,raises(type_error(bool,yes))).
law(set_thread(main,anything),no,raises(type_error(property,anything))).
law(set_thread(main,bad(1)),no,raises(domain_error(thread_property,bad(1)))).
law(set_thread(absent_worker,debug(false)),no,raises(existence_error(thread,absent_worker))).
law(thread_create(true,_,[class(1)]),no,raises(type_error(atom,1))).
law(with_stopped_threads(member(X,[a,b]),[]),X,[a]).
law(with_stopped_threads(fail,[]),no,[]).
law(with_stopped_threads(throw(escape),[]),no,throws(escape)).

named :-
    thread_self(Old),thread_alias(new_worker),thread_self(After),
    (thread_has_console -> Console=yes ; Console=no),
    thread_send_message(main,ready(Old,After,Console)),thread_get_message(finish).
law((thread_create(named,T,[]),thread_get_message(main,ready(B,A,C),[timeout(4)]),
     T==B,thread_property(T,alias(A)),thread_property(A,id(I)),thread_property(T,id(I)),
     garbage_collect,thread_send_message(A,finish),thread_join(T,R),\+is_thread(A)),
    [A,C,R],[[new_worker,no,true]]).

waiting :- thread_self(Me),thread_send_message(main,ready(Me)),thread_get_message(finish).
start(K,D) :-
    thread_create(waiting,K,[alias(K),class(helper),debug(D)]),
    thread_get_message(main,ready(K),[timeout(4)]).
finish(T) :- thread_send_message(T,finish),thread_join(T,true).

law((start(reader1,true),thread_property(reader1,class(helper)),
     set_thread(reader1,debug(false)),set_thread(reader1,debug_mode(true)),
     thread_property(reader1,debug(A)),thread_property(reader1,debug_mode(B)),
     set_thread(reader1,class(reader)),thread_property(reader1,debug_mode(C)),
     thread_property(reader1,class(D)),finish(reader1)),[A,B,C,D],[[false,true,false,reader]]).
law((start(reader2,true),thread_statistics(reader2,D),
     get_dict(id,D,Id),get_dict(status,D,S),get_dict(stacks,D,Areas),
     get_dict(total,Areas,Total),get_dict(usage,Total,N),integer(N),N>0,
     get_dict(time,D,Time),get_dict(cpu,Time,CPU),CPU>=0,get_dict(inferences,Time,I),I>0,
     thread_statistics(reader2,stacks,[G,L]),G>=0,L>=0,
     thread_statistics(reader2,stack_limit,Limit),Limit>=N,
     finish(reader2)),Id-S,[reader2-running]).
law((start(reader3,true),catch(set_thread(reader3,alias(next)),error(E,_),true),
     thread_property(reader3,status(running)),finish(reader3)),E,
    [permission_error('re-alias',thread,reader3)]).
law((start(reader4,true),engine_create(X,member(X,[a,b]),Engine),
     statistics(threads,T),statistics(engines,E),T>=2,E>=1,
     thread_statistics(Engine,D),get_dict(status,D,suspended),engine_destroy(Engine),
     finish(reader4)),ok,[ok]).
law((start(reader5,false),thread_create(true,End,[]),thread_create(fail,Lost,[]),
     ready_join(End),ready_join(Lost),thread_statistics(End,D),get_dict(status,D,true),
     \+get_dict(stacks,D,_),join_threads,\+is_thread(End),\+is_thread(Lost),
     thread_property(reader5,status(running)),finish(reader5)),ok,[ok]).
ready_join(T) :- repeat,(thread_property(T,status(running))->sleep(0.001),fail;!).

% A stopped worker cannot consume its input. Others can still run, and
% every cleanup path releases the pending receive.
receiver(K) :-
    thread_send_message(main,ready(K)),repeat,thread_get_message(M),
    ( M==finish -> ! ; thread_send_message(main,received(K)),fail ).
start_reader(K,Debug) :-
    thread_create(receiver(K),K,[alias(K),debug(Debug)]),
    thread_get_message(main,ready(K),[timeout(4)]).
flow(K,Result) :-
    thread_send_message(K,kick),
    ( thread_get_message(main,received(K),[timeout(0.12)]) -> Result=flowing ; Result=stopped ).
released(K) :- thread_get_message(main,received(K),[timeout(4)]).
law((start_reader(r1,true),start_reader(r2,false),start_reader(r3,true),
     with_stopped_threads((sleep(0.02),flow(r1,A),flow(r2,B),flow(r3,C)),[except([r3])]),
     released(r1),
     catch(with_stopped_threads((sleep(0.02),flow(r2,stopped),throw(done)),
                                [stop_nodebug_threads(true)]),done,true),
     released(r2),\+with_stopped_threads((sleep(0.02),flow(r3,stopped),fail),[]),
     released(r3),finish(r1),finish(r2),finish(r3)),[A,B,C],[[stopped,flowing,flowing]]).

:- initialization((check_laws(thread_tools),halt)).
