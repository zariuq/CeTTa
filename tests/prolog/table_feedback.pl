% An exact self-read does not move an idempotent answer. Exercise the
% guard before, between and after inputs, and with independent keys.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- table maybe/0, price(+,lattice(least/3)), high(+,lattice(greatest/3)),
         start(first), finish(lattice(last_value/3)), ranked(+,min).
maybe :- tnot(maybe).
least(A,B,C) :- C is min(A,B).
greatest(A,B,C) :- C is max(B,A).
last_value(_,B,B).

price(lead,V) :- price(lead,V).
price(lead,4).
price(lead,2) :- maybe.
price(middle,4).
price(middle,V) :- price(middle,V).
price(middle,2) :- maybe.
price(end,4).
price(end,2) :- maybe.
price(end,V) :- price(end,V).
price(reverse,2) :- maybe.
price(reverse,4).
price(reverse,V) :- price(reverse,V).
high(K,V) :- high(K,V).
high(a,2).
high(a,4) :- maybe.
high(b,5).
start(3) :- maybe.
start(4).
start(V) :- start(V).
finish(3).
finish(2) :- maybe.
finish(V) :- finish(V).
ranked(a,4).
ranked(b,5).
ranked(a,2) :- maybe.
ranked(K,V) :- ranked(K,V).

choices(H,Rows) :- findall(H-D,(call(H),answer_residual(H,D)),Rows).
valid(K) :-
    findall(V-D,(price(K,V),answer_residual(price(K,V),D)),L),msort(L,Rows),
    Rows==[2-maybe,4-tnot(maybe)],\+tnot(price(K,_)).
law((forall(member(K,[lead,middle,end,reverse]),valid(K))),ok,[ok]).
law((abolish_all_tables,setup_call_cleanup(debug,valid(end),nodebug)),ok,[ok]).
law((abolish_all_tables,valid(reverse),garbage_collect,valid(lead)),ok,[ok]).
law(choices(high(_,_),Rows),Rows,[[high(a,2)-tnot(maybe),high(a,4)-maybe,high(b,5)-true]]).
law(choices(start(_),Rows),Rows,[[start(3)-maybe,start(4)-tnot(maybe)]]).
law(choices(finish(_),Rows),Rows,[[finish(3)-tnot(maybe),finish(2)-maybe]]).
law(choices(ranked(_,_),Rows),Rows,[[ranked(a,4)-tnot(maybe),ranked(b,5)-true,ranked(a,2)-maybe]]).
law((abolish_table_subgoals(maybe),\+current_table(ranked(_,_),_),valid(lead)),ok,[ok]).

% No premature conclusion for operations that can change the accumulator
% or its key. A late value outside an arithmetic operation's domain still
% goes through the ordinary call and reports the error.
:- table total(lattice(plus/3)), switch(+,lattice(least/3)),
         late(lattice(least/3)), early(lattice(least/3)), vacant(min),
         moved(+,min), noisy(lattice(logged/3)).
:- dynamic seen/1.
total(1).
total(1) :- maybe.
total(V) :- total(V).
switch(a,4).
switch(a,2) :- maybe.
switch(b,V) :- switch(_,V).
late(X) :- late(X).
late(hello).
early(hello).
early(X) :- early(X).
vacant(V) :- vacant(V).
moved(a,1).
moved(b,V) :- moved(a,V).
noisy(4).
noisy(2) :- maybe.
noisy(V) :- noisy(V).
logged(A,B,C) :- C is min(A,B),assertz(seen(C)).

law(total(_),x,raises(permission_error(aggregate,conditional_answers,total/1))).
law(switch(_,_),x,raises(permission_error(aggregate,conditional_answers,switch/2))).
law(late(_),x,raises(type_error(evaluable,hello/0))).
law(early(_),x,raises(type_error(evaluable,hello/0))).
law(vacant(X),X,[]).
law(moved(K,V),K-V,[a-1,b-1]).
law(noisy(_),x,raises(permission_error(aggregate,conditional_answers,noisy/1))).
law((\+seen(_),\+current_table(noisy(_),_)),ok,[ok]).
% The operator may compare the two values or the lengths of two
% paths. Strict and non-strict comparisons choose different tied paths.
:- table condition/0, big(lattice(great/3)), small(lattice(less/3)),
         route(+,lattice(shorter/3)), first_route(+,lattice(not_longer/3)),
         ordered(lattice(smaller/3)), different(lattice(pick/3)),
         late_path(lattice(shorter/3)), side(lattice(effect/3)).
condition :- tnot(condition).
great(X,Y,Z) :- ( X>Y -> Z=X ; Z=Y ).
less(X,Y,Z) :- ( X=<Y -> X=Z ; Y=Z ).
shorter(P,Q,R) :- length(P,X),length(Q,Y),( X<Y -> R=P ; R=Q ).
not_longer(P,Q,R) :- length(P,X),length(Q,Y),( X=<Y -> R=P ; R=Q ).
smaller(A,B,C) :- ( B @< A -> C=B ; C=A ).
pick(A,B,C) :- ( A==B -> C=A ; C=B ).
effect(A,B,C) :- ( A>B -> C=A ; assertz(seen(B)),C=B ).

small(4).
small(2) :- condition.
big(9) :- condition.
big(8).
route(K,X) :- route(K,X).
route(single,[red,blue]).
route(single,[green]) :- condition.
route(tie,[red]).
route(tie,[green]) :- condition.
route(long,[red]).
route(long,[green,blue]) :- condition.
first_route(tie,[red]).
first_route(tie,[green]) :- condition.
ordered(foo).
ordered(bar) :- condition.
different(one).
different(two) :- condition.
late_path(P) :- late_path(P).
late_path(no_list).
side(4).
side(2) :- condition.

law(choices(small(_),L),L,[[small(4)-tnot(condition),small(2)-condition]]).
law(choices(big(_),L),L,[[big(9)-condition,big(8)-tnot(condition)]]).
law(choices(route(single,_),L),L,
    [[route(single,[red,blue])-tnot(condition),route(single,[green])-condition]]).
law(choices(route(tie,_),L),L,
    [[route(tie,[red])-tnot(condition),route(tie,[green])-condition]]).
law(choices(route(long,_),L),L,[[route(long,[red])-true]]).
law(choices(first_route(tie,_),L),L,[[first_route(tie,[red])-true]]).
law(choices(ordered(_),L),L,[[ordered(foo)-tnot(condition),ordered(bar)-condition]]).
law(choices(different(_),L),L,[[different(one)-tnot(condition),different(two)-condition]]).
law(late_path(_),x,raises(type_error(list,no_list))).
law(side(_),x,raises(permission_error(aggregate,conditional_answers,side/1))).
law((\+seen(_),\+current_table(side(_),_)),ok,[ok]).

:- initialization((check_laws(table_feedback),halt)).
