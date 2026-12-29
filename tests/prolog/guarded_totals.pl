% The unconditional input is A. Each of N further proofs contributes B
% precisely when the total falls below T. The position P of A varies.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- discontiguous law/3.
:- dynamic entered/1.
:- table high/1, total(_,lattice(plus/3)).

high(C) :- C=k(_,_,_,T,_),assertz(entered(C)),total(C,V),V>=T.
total(C,V) :- C=k(A,B,N,_,P),between(0,N,K),
             ( K=:=P -> V=A ; tnot(high(C)),V=B ).

decision(C,Hs) :- findall(D,call_delays(high(C),D),Hs).
totals(C,Ts) :- findall(V-D,call_delays(total(C,V),D),L),msort(L,Ts).
read_order(high,C,Hs,Ts) :- decision(C,Hs),totals(C,Ts).
read_order(total,C,Hs,Ts) :- totals(C,Ts),decision(C,Hs).

% Determine the answer independently by bounding it in the two
% possible worlds. Equality of the bounds leaves just one value.
check_case(C,First) :-
    abolish_all_tables,retractall(entered(_)),read_order(First,C,Hs,Ts),
    findall(Q,entered(Q),[C]), C=k(A,B,N,T,_), V is A+B*N,
    ( T=<A -> Hs=[true],Ts=[A-true]
    ; T>V -> Hs=[],Ts=[V-true]
    ; Hs=[high(C)],Ts=[A-total(C,A),V-total(C,V)],
      answer_residual(total(C,A),high(C)),answer_residual(total(C,V),tnot(high(C)))
    ),
    \+tnot(total(C,_)).

example(k(A,B,N,T,P),First) :-
    between(0,2,A),between(0,2,B),between(1,3,N),between(0,9,T),
    between(0,N,P),member(First,[high,total]).
law((example(C,First),\+check_case(C,First)),C-First,[]).
law((findall(1,example(_,_),Cases),length(Cases,N)),N,[1620]).

% In one order the guard is still clause code. In the other it was
% suspended and is now syntax. Both must keep its variable sharing and
% its place after the prefix effect, including inside conjunctions.
:- table selected/1, points(_,lattice(plus/3)).
points(_,1).
points(K,1) :- tnot(selected(K)).
selected(eq) :- points(eq,N), N=2.
selected(identity) :- points(identity,N), N==2.
selected(different) :- points(different,N), N\=1.
selected(alias) :- points(alias,N), Y=N, Y==2.
selected(chain) :- assertz(entered(prefix)), points(chain,N), integer(N), M is N+1, M>2.
selected(nested) :- points(nested,N), (N>1,N=<2), (N=Y,Y==2).
selected(type) :- points(type,N), integer(N).
selected(reject) :- points(reject,N), integer(N), N>2.
selected(never) :- points(never,N), N=1, fail.
selected(effect) :- points(effect,N), N>1, (N==2,assertz(entered(effect))).
selected(draw) :- points(draw,N), N>random(2).
selected(indirect) :- points(indirect,N), Term=random(2), N>Term.
selected(clock) :- points(clock,N), N<cputime.
selected(fixed) :- points(fixed,N), N>0, N=:=1+1.

read_selected(K,H) :- findall(D,call_delays(selected(K),D),H).
read_points(K,L) :- findall(V-D,call_delays(points(K,V),D),Vs), msort(Vs,L).
observe(first,K,H,L) :- read_selected(K,H),read_points(K,L).
observe(last,K,H,L) :- read_points(K,L),read_selected(K,H).
fresh_read(K,H,L) :-
    member(Order,[first,last]), abolish_all_tables, retractall(entered(_)),
    observe(Order,K,H,L).
open_guard(K) :-
    fresh_read(K,[selected(K)],[1-points(K,1),2-points(K,2)]),
    answer_residual(points(K,1),selected(K)),
    answer_residual(points(K,2),tnot(selected(K))).
law((member(K,[eq,identity,different,alias,nested,fixed]),open_guard(K)),K,
    [eq,eq,identity,identity,different,different,alias,alias,nested,nested,fixed,fixed]).
law((open_guard(chain),findall(P,retract(entered(P)),Ps)),Ps,[[prefix],[prefix]]).
law(fresh_read(type,H,L),H-L,[[true]-[1-true],[true]-[1-true]]).
law(fresh_read(reject,H,L),H-L,[[]-[2-true],[]-[2-true]]).
law(fresh_read(never,H,L),H-L,[[]-[2-true],[]-[2-true]]).
blocked(K) :-
    member(Order,[first,last]), abolish_all_tables, retractall(entered(_)),
    set_random(seed(42)), random_property(state(Before)),
    catch(observe(Order,K,_,_),error(permission_error(aggregate,conditional_answers,points/2),_),
          Refused=yes),
    Refused==yes, random_property(state(After)), Before==After,
    \+entered(_), \+current_table(selected(K),_), \+current_table(points(K,_),_).
law((member(K,[effect,draw,indirect,clock]),blocked(K)),K,
    [effect,effect,draw,draw,indirect,indirect,clock,clock]).

% A projection can keep the condition without inspecting it. A side
% effect cannot be run for both alternatives to learn what it would do.
:- table unsafe/0, amount(lattice(plus/3)).
unsafe :- amount(X),assertz(entered(X)).
amount(1).
amount(1) :- tnot(unsafe).
law(( abolish_all_tables,retractall(entered(_)),
      catch(unsafe,error(permission_error(aggregate,conditional_answers,amount/1),_),R=blocked),
      \+entered(_),\+current_table(unsafe,_) ),R,[blocked]).

:- initialization((check_laws(guarded_totals),halt)).
