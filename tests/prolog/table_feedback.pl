% An exact self-read does not move an idempotent answer. Exercise the
% guard before, between and after inputs, and with independent keys.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- discontiguous law/3.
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

% Computed keys can use earlier keys. The losing row is absent only
% in the resolutions that admit the winning row.
:- table direct(lattice(near/3)), scored(lattice(near_keys/3)),
         reversed(lattice(near_keys/3)), tied(lattice(tie_last/3)),
         triple(lattice(distance/3)), expanded(lattice(distance/3)),
         big_key(lattice(near_keys/3)), path_key(lattice(path_score/3)).
near(A,B,C) :- (abs(A-5) =< abs(B-5) -> C=A ; C=B).
near_keys(A,B,C) :- X is abs(A-5), Y is abs(B-5), (X =< Y -> C=A ; C=B).
tie_last(A,B,C) :- (abs(A-5) < abs(B-5) -> C=A ; C=B).
distance(A,B,C) :- X is B-A, D is abs(X), C is A + 2*D.
path_score(A,B,C) :- length(A,X), length(B,Y), D is X-Y, (D > 0 -> C=B ; C=A).
direct(1).
direct(7) :- condition.
scored(1).
scored(7) :- condition.
scored(X) :- scored(X).
reversed(7) :- condition.
reversed(1).
tied(3).
tied(7) :- condition.
triple(2).
triple(5) :- condition.
triple(4).
expanded(2).
expanded(5) :- condition.
big_key(-9999999999999999999999999999).
big_key(9) :- condition.
path_key([a,b]).
path_key([c]) :- condition.

law(choices(direct(_),L),L,[[direct(1)-tnot(condition),direct(7)-condition]]).
law(choices(scored(_),L),L,[[scored(1)-tnot(condition),scored(7)-condition]]).
law(choices(reversed(_),L),L,[[reversed(7)-condition,reversed(1)-tnot(condition)]]).
law(choices(tied(_),L),L,[[tied(3)-tnot(condition),tied(7)-condition]]).
law(choices(expanded(_),L),L,[[expanded(2)-tnot(condition),expanded(8)-condition]]).
law(choices(triple(_),L),L,[[triple(6)-tnot(condition),triple(16)-condition]]).
law(choices(big_key(_),L),L,
    [[big_key(-9999999999999999999999999999)-tnot(condition),big_key(9)-condition]]).
law(choices(path_key(_),L),L,[[path_key([a,b])-tnot(condition),path_key([c])-condition]]).
law((abolish_all_tables,garbage_collect,choices(scored(_),L)),L,
    [[scored(1)-tnot(condition),scored(7)-condition]]).

% Do not evaluate a term with unknown, overwritten or result slots,
% or a call that can observe effects. No speculative state escapes.
:- table forward_key(lattice(forward/3)), self_key(lattice(self/3)),
         changed_key(lattice(overwrite/3)), output_key(lattice(read_result/3)),
         late_effect(lattice(observed/3)), early_effect(lattice(poll/3)),
         bad_key(lattice(undefined_test/3)), cyclic_sum(lattice(distance/3)),
         wrong_domain(lattice(near_keys/3)).
forward(A,B,C) :- X is A+Y, Y is B, C is X.
self(A,B,C) :- X is A+X, C is X+B.
overwrite(A,B,C) :- X is A, X is B, C is X.
read_result(A,B,C) :- X is A+C, C is X+B.
observed(A,B,C) :- X is A+B, assertz(seen(X)), C is X.
poll(A,B,C) :- (A =< B+random(10) -> C=A ; C=B).
undefined_test(A,B,C) :- (A < B div 0 -> C=A ; C=B).
forward_key(1).
forward_key(2) :- condition.
self_key(1).
self_key(2) :- condition.
changed_key(1).
changed_key(2) :- condition.
output_key(1).
output_key(2) :- condition.
late_effect(1).
late_effect(2) :- condition.
early_effect(1).
early_effect(2) :- condition.
bad_key(1).
bad_key(2) :- condition.
cyclic_sum(1).
cyclic_sum(2) :- condition.
cyclic_sum(X) :- cyclic_sum(X).
wrong_domain(a).
wrong_domain(2) :- condition.

law(forward_key(_),x,raises(permission_error(aggregate,conditional_answers,forward_key/1))).
law(self_key(_),x,raises(permission_error(aggregate,conditional_answers,self_key/1))).
law(changed_key(_),x,raises(permission_error(aggregate,conditional_answers,changed_key/1))).
law(output_key(_),x,raises(permission_error(aggregate,conditional_answers,output_key/1))).
law(late_effect(_),x,raises(permission_error(aggregate,conditional_answers,late_effect/1))).
law(early_effect(_),x,raises(permission_error(aggregate,conditional_answers,early_effect/1))).
law(bad_key(_),x,raises(permission_error(aggregate,conditional_answers,bad_key/1))).
law(cyclic_sum(_),x,raises(permission_error(aggregate,conditional_answers,cyclic_sum/1))).
law(wrong_domain(_),x,raises(permission_error(aggregate,conditional_answers,wrong_domain/1))).
law((\+seen(_),\+current_table(late_effect(_),_),\+current_table(bad_key(_),_)),ok,[ok]).
law((abolish_all_tables,set_random(seed(37)),random_property(state(S)),
     catch(early_effect(_),error(permission_error(aggregate,conditional_answers,_),_),R=blocked),
     random_property(state(T)),S==T,\+current_table(early_effect(_),_)),R,[blocked]).

:- initialization((check_laws(table_feedback),halt)).
