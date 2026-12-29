% A completed general call can supply a more specific positive
% question. Reflection still looks up exact variants. A negative
% question enters the exact variant, including its effects.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(wfs)).
:- use_module(library(dif)).
:- dynamic ran/1.
:- table p/2 as subsumptive.
:- table q/2.
:- table conditional/2 as subsumptive.
:- table path/2 as subsumptive.

p(A,B) :- assertz(ran(p(A,B))),member(A-B,[red-1,red-2,blue-2]).
q(A,B) :- assertz(ran(q(A,B))),member(A-B,[red-1,red-2,blue-2]).
conditional(x,a) :- undefined.
conditional(y,b).
path(X,Y) :- arc(X,Y).
path(X,Z) :- arc(X,Y),path(Y,Z).
arc(a,b).
arc(b,c).
arc(c,a).

start :- abolish_all_tables,retractall(ran(_)).
events(L) :- findall(G,retract(ran(G)),L).
collect(G,Sorted) :- findall(G,G,All),msort(All,Sorted).

law((start,collect(p(_,_),_),collect(p(red,_),L),\+current_table(p(red,_),_),
     current_table(p(_,_),_),events(E)),L-E,[[p(red,1),p(red,2)]-[p(_,_)]]).
law((start,collect(p(_,_),_),p(red,2),\+p(white,2),events(E)),E,[[p(_,_)]]).
law((start,collect(p(_,_),_),\+ p(X,X),events(E)),E,[[p(_,_)]]).
law((start,collect(p(X,X),[]),p(red,1),events(E)),E,[[p(Y,Y),p(red,1)]]).
law((start,collect(p(red,_),_),collect(p(_,_),_),collect(p(red,_),_),events(E)),E,
    [[p(red,_),p(_,_)]]).
law((start,collect(q(_,_),_),collect(q(red,_),L),current_table(q(red,_),_),events(E)),
    L-E,[[q(red,1),q(red,2)]-[q(_,_),q(red,_)]]).
law((start,collect(p(_,_),_),tnot(p(white,1)),current_table(p(white,1),_),events(E)),
    E,[[p(_,_),p(white,1)]]).
law((start,collect(p(_,_),_),\+tnot(p(red,1)),current_table(p(red,1),_),events(E)),
    E,[[p(_,_),p(red,1)]]).
law((start,collect(p(_,_),_),garbage_collect,collect(p(blue,_),L),events(E)),
    L-E,[[p(blue,2)]-[p(_,_)]]).
law((start,collect(p(_,_),_),abolish_table_subgoals(p(red,_)),collect(p(blue,_),L),events(E)),
    L-E,[[p(blue,2)]-[p(_,_),p(blue,_)]]).
law((start,collect(p(_,_),_),dif(X,red),
     catch(p(X,_),error(type_error(free_of_attvar,user:p(_,_)),_),F=blocked)),F,[blocked]).
law((start,collect(conditional(_,_),_),call_delays(conditional(x,a),D),D\==true),yes,[yes]).
law((start,collect(conditional(_,_),_),call_delays(conditional(y,b),D)),D,[true]).
law((start,collect(path(_,_),L),length(L,N),collect(path(a,_),A)),N-A,
    [9-[path(a,a),path(a,b),path(a,c)]]).

:- initialization((check_laws(subsumptive_calls),halt),main).
