% The unconditional input is A. Each of N further proofs contributes B
% precisely when the total falls below T. The position P of A varies.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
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
