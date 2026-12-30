% Monotonic listeners. No handler on initial reads, duplicate derivations,
% ordinary tables or rebuilding after a lost input.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(aggregate)).
:- dynamic row/1 as monotonic.
:- dynamic event/1.
:- table (low/1,mid/1,high/1,other/1,twin/1,partial/1,shared_rows/1) as monotonic.
:- table later/1 as (monotonic,lazy).
:- table ordinary/1 as incremental.
low(X) :- row(X).
mid(X) :- low(X).
high(X) :- mid(X).
other(X) :- row(X).
twin(X) :- low(X).
twin(X) :- low(X).
partial(X) :- row(A),dif(X,A).
shared_rows(X) :- row(X),assertz(event(input(X))).
later(X) :- row(X).
ordinary(X) :- row(X).
:- table above/1 as monotonic.
above(X) :- shared_rows(X),assertz(event(read(X))).
:- table possible/1 as monotonic.
possible(X) :- row(X),undefined.

put(Action,Term) :- assertz(event(Action-Term)).
report(new_answer,user:Head) :- assertz(event(Head)).
refuse(new_answer,H) :- assertz(event(refused(H))),fail.
stop(new_answer,_) :- throw(stopped).
loose(new_answer,user:partial(X)) :-
    ( X=bad -> assertz(event(bare)) ; assertz(event(restricted)) ).
again(new_answer,user:low(1)) :- !,
    answers(low,A),assertz(event(first(A))),assertz(row(2)).
again(new_answer,user:low(X)) :- answers(low,A),assertz(event(seen(X,A))).
events(Es) :- findall(E,retract(event(E)),Es).
answers(Name,Rows) :- findall(X,call(Name,X),Xs),msort(Xs,Rows).
init :- abolish_all_tables,retractall(row(_)),retractall(event(_)).
listen([], _).
listen([Name|Names],Closure) :- prolog_listen(Name/1,Closure),listen(Names,Closure).
unlisten([], _).
unlisten([Name|Names],Closure) :- prolog_unlisten(Name/1,Closure),unlisten(Names,Closure).
:- meta_predicate during(+,+,0).
during(Names,Closure,Goal) :-
    setup_call_cleanup(listen(Names,Closure),once(Goal),unlisten(Names,Closure)).

% A relation without direction, closed over chains. N separate pairs have 4*N*N tables, and
% twice as many pairs cost about four times as much, not sixteen times.
:- dynamic pair/2 as monotonic.
:- table joined/2 as monotonic.
joined(X,Y) :- joined(Y,X).
joined(X,Y) :- joined(X,Z), joined(Z,Y).
joined(X,Y) :- pair(X,Y).
pairs(N,Count) :-
    abolish_all_tables, retractall(pair(_,_)), ignore(joined(_,_)),
    forall(between(1,N,I),(J is -I, assertz(pair(I,J)))),
    aggregate_all(count,joined(_,_),Count).
last_pair(N,Work) :-
    pairs(N,_), garbage_collect, J is -N-1, I is N+1,
    statistics(inferences,A), assertz(pair(I,J)), statistics(inferences,B), Work is B-A.
law((pairs(3,A),pairs(7,B)),A-B,[12-28]).
law((last_pair(5,A),last_pair(10,B),B<8*A),ok,[ok]).
law((init,during([low],put,(assertz(row(a)),answers(low,[a]),events(A),
     assertz(row(b)),events(B),answers(low,[a,b]),assertz(row(b)),events(C)))),
    [A,B,C],[[[],[new_answer-(user:low(b))],[]]]).
law((init,during([low,twin,other,mid,high],report,
     (answers(high,[]),answers(twin,[]),answers(other,[]),
      assertz(row(1)),events(A),garbage_collect,assertz(row(2)),events(B)))),
    A-B,[[low(1),mid(1),high(1),twin(1),other(1)]-[low(2),mid(2),high(2),twin(2),other(2)]]).
law((init,answers(low,[]),\+low(a),
     during([low],report,(assertz(row(a)),events(A),assertz(row(a)),events(B)))),
    A-B,[[low(a),low(a)]-[]]).
law((init,during([later],report,(answers(later,[]),assertz(row(a)),events(A),
      answers(later,[a]),events(B)))),A-B,[[later(a)]-[]]).
law((init,during([low],report,
     (assertz(row(a)),answers(low,[a]),retract(row(a)),assertz(row(b)),events(A),
      answers(low,[b]),events(B),assertz(row(c)),events(C)))),
    [A,B,C],[[[],[],[low(c)]]]).
law((init,during([ordinary],report,(answers(ordinary,[]),assertz(row(x)),events(L)))),L,[[]]).
law((init,answers(low,[]),during([low],report,
     during([low],refuse,(assertz(row(1)),events(A),answers(low,B))))),A-B,
    [[refused(user:low(1))]-[1]]).
law((init,answers(low,[]),during([low],again,(assertz(row(1)),events(A),answers(low,B)))),
    A-B,[[first([1]),seen(2,[1,2])]-[1,2]]).
law((init,answers(partial,[]),during([partial],loose,(assertz(row(bad)),events(A)))),
    A,[[restricted]]).
law((init,answers(low,[]),during([low],report,
     (\+ transaction((assertz(row(a)),fail)),events(A),answers(low,B),
      transaction(assertz(row(b))),events(C),answers(low,D)))),
    [A,B,C,D],[[[],[],[low(b)],[b]]]).
law((init,assertz(row(1)),answers(above,[1]),events(A),
     during([shared_rows,above],report,(assertz(row(2)),events(B),garbage_collect,
        assertz(row(3)),events(C),answers(above,[1,2,3])))),
    [A,B,C],[[[input(1),read(1)],[input(2),shared_rows(2),read(2),above(2)],
                                 [input(3),shared_rows(3),read(3),above(3)]]]).
law((init,answers(low,[]),during([low],report,(assertz(row(a)),events(A))),
     assertz(row(b)),events(B)),A-B,[[low(a)]-[]]).
law((init,answers(low,[]),during([low],report,
     (assertz(row(pair(X,X))),events(A),assertz(row(pair(Y,Y))),events(B),
      assertz((row(Z):-member(Z,[a,b]))),events(C)))),
    [A,B,C],[[[low(pair(V,V))],[],[low(a),low(b)]]]).

% Under rollback the source and table agree immediately. Neither an
% exception nor an unresolved proof may publish a plain new answer.
law((init,answers(low,[]),during([low],stop,
     (catch(assertz(row(a)),Ball,true),Ball==stopped,\+row(a),answers(low,A),
      abolish_all_tables,answers(low,B)))),A-B,[[]-[]]).
law((init,answers(possible,[]),during([possible],report,
     (catch(assertz(row(a)),error(E,_),true),
      E=permission_error(notify,conditional_answers,_),events(L),\+row(a),answers(possible,[])))),
    L,[[]]).

:- initialization((check_laws(table_events),halt)).
