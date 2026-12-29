% An existential premise has one truth value at the boundary of
% its proof. A successful instance entails existence in either order.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- discontiguous law/3.
:- table unknown/1, other/1, possible/0, price(+,lattice(least/3)), ranked(+,min),
         lookup(+,lattice(unsafe/3)), translated(lattice(plus/3)), discard/1.

unknown(X) :- tnot(unknown(X)).
other(X) :- tnot(other(X)).
possible :- tnot(possible).
discard(_).
least(A,B,C) :- C is min(A,B).
unsafe(_,_,_) :- throw(unexpected_join).
price(open,4).
price(open,2) :- unknown(_).
price(reversed,2) :- unknown(_).
price(reversed,4).
price(negative,4).
price(negative,2) :- tnot(unknown(_)).
price(pair,4).
price(pair,2) :- unknown(_), other(_).
price(shared,4).
price(shared,2) :- unknown(X), other(X).
price(banned,4).
price(banned,2) :- unknown(X), dif(X,forbidden).
price(both,4) :- unknown(_).
price(both,2) :- unknown(_).
price(neither,4) :- tnot(unknown(_)).
price(neither,2) :- unknown(_).
ranked(a,4).
ranked(a,2) :- unknown(_).
translated(N) :- price(open,N).
translated(1) :- unknown(_).

% The old answer and the new one cannot hold together. No world
% requires running a callback, even when the proof of a named instance
% is encountered before the question about the whole family.
lookup(first,4) :- tnot(unknown(_)).
lookup(first,2) :- unknown(X), X=red.
lookup(last,2) :- unknown(X), X=red.
lookup(last,4) :- tnot(unknown(_)).
lookup(same,4) :- unknown(_).
lookup(same,2) :- unknown(X), X=red.

answers(K,Vs) :-
    findall(V-D,(price(K,V),answer_residual(price(K,V),D)),L),msort(L,Vs).
blocked(K) :-
    catch(price(K,_),error(permission_error(aggregate,conditional_answers,price/2),_),Refused=yes),
    Refused==yes, \+current_table(price(K,_),_).
law((member(K,[open,reversed,neither]),answers(K,L),\+tnot(price(K,_))),K-L,
    [open-[2-unknown(_),4-tnot(unknown(_))],
     reversed-[2-unknown(_),4-tnot(unknown(_))],
     neither-[2-unknown(_),4-tnot(unknown(_))]]).
law(answers(negative,L),L,[[2-tnot(unknown(_)),4-unknown(_)]]).
law((answers(both,L),tnot(price(both,_))),L,[[2-unknown(_)]]).
law((answers(pair,L),member(2-D,L),D=(A,B),
     (A=unknown(X),B=other(Y);A=other(Y),B=unknown(X)),var(X),var(Y),X\==Y),ok,[ok]).
law((member(K,[shared,banned]),blocked(K)),K,[shared,banned]).
law((findall(V,ranked(a,V),Vs),answer_residual(ranked(a,2),D)),Vs-D,[[4,2]-unknown(_)]).
law((member(K,[first,last]),findall(V,lookup(K,V),Vs),msort(Vs,S)),K-S,
    [first-[2,4],last-[2,4]]).
law(lookup(same,_),ok,raises(permission_error(aggregate,conditional_answers,lookup/2))).
law((discard(1),discard(2),discard(3),findall(N,translated(N),Vs),
     abolish_table_subgoals(discard(_)),discard(4),garbage_collect,
     answer_residual(translated(3),D),answer_residual(translated(4),E),
     abolish_table_subgoals(unknown(_)),\+current_table(translated(_),_)),
    Vs-D-E,[[4,3]-unknown(_)-tnot(unknown(_))]).
law((abolish_all_tables,answers(open,L),garbage_collect,answers(reversed,R),L=@=R),ok,[ok]).

:- initialization((check_laws(quantified_joins),halt)).
