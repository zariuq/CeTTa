% The collector can be stopped between turns. A stop does not change
% the scheduling preference and cannot consume another thread's answer.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic row/1.
:- discontiguous law/3.

saved(G) :-
    current_prolog_flag(gc_thread,Before),
    setup_call_cleanup(true,G,set_prolog_gc_thread(Before)).
swept :-
    statistics(agc,A), garbage_collect_atoms,statistics(agc,B),B>A.
view(Mode) :-
    set_prolog_gc_thread(Mode),
    retractall(row(_)),assertz(row(a)),assertz(row(b)),assertz(row(b)),
    findall(X,(row(X),retractall(row(_)),assertz(row(c)),
               garbage_collect_clauses,garbage_collect_atoms,set_prolog_gc_thread(stop)),Xs),
    Xs==[a,b,b],findall(Y,row(Y),[c]).
reader :-
    thread_get_message(read),
    garbage_collect_atoms,set_prolog_gc_thread(stop),
    thread_send_message(main,reading),
    thread_get_message(finish).
worker(G) :- thread_create(G,T,[]),thread_join(T,true).

% Do not intern the sought atom while asking whether the queue holds it.
spelling([113,114,115,116,117,118,119,120,121,122,118,120,117,122]).
put_name(Q) :- spelling(C),atom_codes(A,C),thread_send_message(Q,packet(A)).
known :- spelling(C),current_atom(A),atom_codes(A,Codes),C==Codes,!.

law(current_prolog_flag(gc_thread,V),V,[true]).
law(saved((set_prolog_gc_thread(false),current_prolog_flag(gc_thread,V))),V,[false]).
law(saved((set_prolog_gc_thread(false),set_prolog_gc_thread(stop),
           current_prolog_flag(gc_thread,V))),V,[false]).
law(saved((set_prolog_gc_thread(true),set_prolog_gc_thread(stop),set_prolog_gc_thread(stop),
           current_prolog_flag(gc_thread,V))),V,[true]).
law(saved((set_prolog_flag(gc_thread,off),current_prolog_flag(gc_thread,A),
           set_prolog_flag(gc_thread,on),current_prolog_flag(gc_thread,B))),A-B,[false-true]).
law(set_prolog_gc_thread(_),x,raises(instantiation_error)).
law(set_prolog_gc_thread(start),x,raises(domain_error(gc_thread,start))).
law(set_prolog_gc_thread(1),x,raises(domain_error(gc_thread,1))).
law(set_prolog_gc_thread(on),x,raises(domain_error(gc_thread,on))).
law(set_prolog_flag(gc_thread,stop),x,raises(type_error(bool,stop))).
law(set_prolog_flag(agc_margin,-1),x,raises(domain_error(not_less_than_zero,-1))).
law(setup_call_cleanup(message_queue_create(Q),
       (garbage_collect_atoms,\+known,put_name(Q),garbage_collect,garbage_collect_atoms,known),
       message_queue_destroy(Q)),ok,[ok]).
law(saved((set_prolog_gc_thread(false),swept,set_prolog_gc_thread(true),swept,
           set_prolog_gc_thread(stop),swept)),ok,[ok]).
law(saved(view(true)),ok,[ok]).
law(saved(view(false)),ok,[ok]).
law(saved((set_prolog_gc_thread(true),dif(X,banned),garbage_collect_atoms,
           set_prolog_gc_thread(stop),\+ X=banned, X=ok)),X,[ok]).
law(saved((set_prolog_gc_thread(true),worker(set_prolog_gc_thread(false)),
           current_prolog_flag(gc_thread,V))),V,[true]).
law(saved((set_prolog_gc_thread(false),worker(current_prolog_flag(gc_thread,false)),
           current_prolog_flag(gc_thread,V))),V,[false]).
law(saved((set_prolog_gc_thread(true),swept,thread_create(reader,T,[]),
           thread_send_message(T,read),thread_get_message(main,reading,[timeout(5)]),
           set_prolog_gc_thread(stop),thread_send_message(T,finish),thread_join(T,true),swept)),ok,[ok]).
law(saved((set_prolog_gc_thread(true),swept,
           engine_create(X,member(X,[a,b]),E),engine_next(E,a),
           set_prolog_gc_thread(stop),swept,engine_next(E,b),engine_destroy(E))),ok,[ok]).

:- initialization((check_laws(collector_turns),halt),main).
