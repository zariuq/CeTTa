:- use_module(laws).
:- use_module(library(tableutil)).
:- use_module(library(lists)).
:- dynamic input/2 as incremental.
:- dynamic evaluated/1.
:- table (client/2, child/2) as incremental.
:- table ordinary/1.
:- table limited/1, uncertain/0, mixed/2.
limited(X) :- dif(X,forbidden).
uncertain :- tnot(uncertain).
mixed(X,X) :- limited(X),uncertain.
client(K,X) :- assertz(evaluated(client)),child(K,X).
child(K,X) :- assertz(evaluated(child)),input(K,X),X<10.
ordinary(a).
ordinary(a).
ordinary(b).

read_all(Goal) :- findall(Goal,Goal,_).
start :- abolish_all_tables,retractall(input(_,_)),retractall(evaluated(_)),
         assertz(input(a,1)),read_all(client(a,_)).
refresh(G,N,M) :- table_statistics(G,invalidated,N),table_statistics(G,reevaluated,M).
counts(G,N,M) :- table_statistics(G,tables,N),table_statistics(G,answers,M).
events(L) :- findall(T,evaluated(T),L0),msort(L0,L).

law((abolish_all_tables,findall(K-V,table_statistics(K,V),Stats)),Stats,[[tables-0]]).
law((start,table_statistics(tables,T),table_statistics(answers,A),
     table_statistics(dependency_nodes,D),table_statistics(input(a,_),dependency_space,S),S>0,
     table_statistics(client(a,_),space,B),B>0,events(L)),[T,A,D,L],[[2,2,1,[child,client]]]).
law((start,table_statistics(client(a,_),complete_call,A),
     read_all(client(a,_)),read_all(client(a,_)),table_statistics(client(a,_),complete_call,B),
     N is B-A,events(L)),N-L,[2-[child,client]]).
law((start,read_all(ordinary(_)),table_statistics(ordinary(_),duplicate_ratio,D),
     counts(ordinary(_),T,N),\+table_statistics(ordinary(_),invalidated,_)),
    [D,T,N],[[0.5,1,2]]).
law((start,assertz(input(b,9)),refresh(client(a,_),0,0),assertz(input(a,11)),
     assertz(input(a,12)),refresh(client(a,_),I0,R0),read_all(client(a,_)),
     refresh(client(a,_),I,R),refresh(child(a,_),J,S),events(L)),
    [I0,R0,I,R,J,S,L],[[1,0,1,0,1,1,[child,child,client]]]).
law((start,forall(between(1,4,_),(assertz(input(a,11)),read_all(child(a,_)))),
     refresh(client(a,_),I,R),refresh(child(a,_),J,S),events(L)),
    [I,R,J,S,L],[[4,0,4,4,[child,child,child,child,child,client]]]).
law((start,assertz(input(a,2)),read_all(client(a,_)),refresh(client(a,_),I,R),
     refresh(child(a,_),J,S),counts(client(a,_),1,N),events(L)),
    [I,R,J,S,N,L],[[1,1,1,1,2,[child,child,client,client]]]).
law((start,read_all(client(b,_)),read_all(client(c,_)),
     counts(client(_,_),Before,N),abolish_table_subgoals(client(b,_)),
     read_all(ordinary(_)),garbage_collect,counts(client(_,_),After,M)),
    [Before,N,After,M],[[3,1,2,1]]).
law((start,table_statistics(client(a,1),tables,T),table_statistics(client(b,_),tables,N)),
    T-N,[1-0]).
law((start,table_statistics(client(a,_),answers,2)),no,[]).
law(table_statistics(no_such_key,_),no,raises(domain_error(tstat_key,no_such_key))).
law((start,with_output_to(string(T),tdump(client(_,_),[limit(1)])),
     once(sub_string(T,_,_,_,"client(a,1)")),events(L)),L,[[child,client]]).
law((abolish_all_tables,read_all(limited(_)),
     with_output_to(string(T),tdump(limited(_))),
     once(sub_string(T,_,_,_,"limited(A), dif(A,forbidden)"))),ok,[ok]).
law((abolish_all_tables,read_all(uncertain),with_output_to(string(T),tdump(uncertain)),
     once(sub_string(T,_,_,_,"uncertain :- tnot(uncertain)"))),ok,[ok]).
law((abolish_all_tables,read_all(ordinary(_)),
     with_output_to(string(T),tdump(ordinary(_),[limit(0)])),
     \+sub_string(T,_,_,_,"ordinary(a)"),\+sub_string(T,_,_,_,"ordinary(b)")),ok,[ok]).
% The reference tries to number an attributed term directly here.
law((abolish_all_tables,read_all(mixed(_,_)),with_output_to(string(T),tdump(mixed(_,_))),
     once(sub_string(T,_,_,_,"mixed(A,A) :- uncertain, dif(A,forbidden)"))),ok,[ok]).

:- initialization((check_laws(table_statistics),halt)).
