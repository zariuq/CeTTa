% An explicit snapshot is an owned term. The database gives cursors
% their own read lifetime once a call has selected its view.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic row/1, child/1, parent/1.
:- discontiguous law/3.

reset_rows :- retractall(row(_)),assertz(row(a)),assertz(row(b)),assertz(row(b)).
all_rows(S,L) :- findall(X,db_snapshot_call(S,row(X)),L).
entries(S,L) :- findall(X,db_snapshot_clause(S,row(X),true),L).
replace_rows :- retractall(row(_)),asserta(row(later)),garbage_collect_clauses.
released(S) :-
    catch((all_rows(S,_),fail),error(existence_error(db_snapshot,Obj),_),Obj==S).
take_once(S,X) :-
    db_snapshot_call(S,row(X)),db_snapshot_close(S),garbage_collect,garbage_collect_clauses.
inspect_once(S,X) :-
    db_snapshot_clause(S,row(X),true),db_snapshot_close(S),garbage_collect,garbage_collect_clauses.
first_read(S,X) :-
    db_snapshot_call(S,row(X)),garbage_collect_clauses.
rollback(Gone) :-
    \+ transaction((db_snapshot(S),nb_setval(rolled_view,S),fail)),
    nb_getval(rolled_view,Gone),nb_delete(rolled_view).

law((db_snapshot(A),db_snapshot(B),A\==B,atomic(A),\+atom(A),blob(A,db_snapshot),
     duplicate_term(A,C),C==A,db_snapshot_close(A),db_snapshot_close(B)),ok,[ok]).
law(db_snapshot(42),bad,[]).
law(db_snapshot_close(_),bad,raises(instantiation_error)).
law(db_snapshot_close(unknown),bad,raises(type_error(db_snapshot,unknown))).
law(db_snapshot_close(9),bad,raises(permission_error(close,db_snapshot,9))).
law((reset_rows,db_snapshot(S),copy_term(S,T),db_snapshot_close(T),
     db_snapshot_close(S),blob(S,db_snapshot),released(S)),ok,[ok]).
law((reset_rows,db_snapshot(S),replace_rows,garbage_collect,all_rows(S,A),entries(S,B),
     findall(Y,row(Y),Now),db_snapshot_close(S)),A-B-Now,[[a,b,b]-[a,b,b]-[later]]).
law((reset_rows,db_snapshot(S),replace_rows,findall(X,take_once(S,X),L),released(S)),L,[[a,b,b]]).
law((reset_rows,db_snapshot(S),replace_rows,findall(X,inspect_once(S,X),L),released(S)),L,[[a,b,b]]).
law((reset_rows,db_snapshot(A),assertz(row(c)),db_snapshot(B),replace_rows,
     db_snapshot_close(B),all_rows(A,Left),db_snapshot_close(A)),Left,[[a,b,b]]).
law((reset_rows,db_snapshot(S),transaction((assertz(row(c)),all_rows(S,L))),
     db_snapshot_close(S)),L,[[a,b,b]]).
law((reset_rows,transaction((asserta(row(first)),db_snapshot(S),
     transaction((retractall(row(a)),db_snapshot(T))),assertz(row(last)),
     all_rows(S,A),all_rows(T,B))),released(S),released(T)),A-B,[[first,a,b,b]-[first,b,b]]).
law((reset_rows,transaction((db_snapshot(A),rollback(B),released(B),entries(A,L))),
     released(A)),L,[[a,b,b]]).
law((reset_rows,snapshot(db_snapshot(S)),released(S)),ok,[ok]).
law((reset_rows,db_snapshot(S),thread_create(replace_rows,T,[]),thread_join(T,true),
     all_rows(S,L),db_snapshot_close(S)),L,[[a,b,b]]).
law((reset_rows,db_snapshot(S),thread_create(all_rows(S,_),T,[]),
     thread_join(T,exception(error(permission_error(access,db_snapshot,S),_))),
     all_rows(S,L),db_snapshot_close(S)),L,[[a,b,b]]).
law((reset_rows,db_snapshot(S),thread_create(db_snapshot_close(S),T,[]),
     thread_join(T,exception(error(permission_error(close,db_snapshot,S),_))),
     entries(S,L),db_snapshot_close(S)),L,[[a,b,b]]).
law((reset_rows,engine_create(X,(db_snapshot(S),first_read(S,X)),E),
     engine_next(E,A),replace_rows,garbage_collect_atoms,engine_next(E,B),
     engine_next(E,C),engine_destroy(E)),[A,B,C],[[a,b,b]]).
law((retractall(parent(_)),retractall(child(_)),assertz(child(old)),
     assertz((parent(X):-child(X))),db_snapshot(S),retractall(child(_)),assertz(child(new)),
     findall(Z,db_snapshot_call(S,parent(Z)),L),db_snapshot_close(S)),L,[[new]]).
law((db_snapshot_scope(S,true),Next is S+1,\+db_snapshot_scope(Next,true)),ok,[ok]).
law((reset_rows,db_snapshot_scope(S,(db_snapshot(B),replace_rows,all_rows(S,A),all_rows(B,C))),
     released(S),all_rows(B,D),db_snapshot_close(B)),A-C-D,[[a,b,b]-[a,b,b]-[a,b,b]]).

:- initialization((check_laws(saved_views),halt),main).
