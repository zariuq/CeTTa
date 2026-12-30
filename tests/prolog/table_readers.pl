% A clause that reads a growing table goes on from there with each new answer, once. What comes
% before the read does not run again.
:- use_module(laws).
:- use_module(library(aggregate)).
:- use_module(library(lists)).
:- use_module(library(wfs)).
:- discontiguous law/3.
:- dynamic done/1, edge/2.
:- table count/1, sum/1, joined/2, steps/1, one/1, other/1, caught/1, chosen/1, cut/1,
         perhaps/1, unknown/1, stops/1, terms/1, word//0, path/2, hop/2, maybe_path/2, unsure/0.

count(X) :- count(Y), Y < 5, X is Y+1, assertz(done(X)).
count(1).
law((retractall(done(_)),aggregate_all(count,count(_),N),findall(X,done(X),Xs)),N-Xs,[5-[2,3,4,5]]).
% Several reads in one clause, also of other tables.
sum(X) :- sum(Y), sum(Z), X is Y+Z, X < 9.
sum(1).
law(sorted(X,sum(X),L),L,[[1,2,3,4,5,6,7,8]]).
joined(X,Y) :- joined(X,Z), joined(Z,Y).
joined(1,2).
joined(2,3).
joined(3,1).
law(sorted(X-Y,joined(X,Y),L),L,[[1-1,1-2,1-3,2-1,2-2,2-3,3-1,3-2,3-3]]).
law(sorted(Y,joined(2,Y),L),L,[[1,2,3]]).
one(X) :- other(X).
one(1).
other(X) :- one(Y), Y < 6, X is Y+1.
law((sorted(X,one(X),L),sorted(X,other(X),M)),L-M,[[1,2,3,4,5,6]-[2,3,4,5,6]]).
% A choice before the read, a condition after it, a handler around it, a cut before it.
steps(X) :- member(M,[1,2]), steps(Y), Y < 6, X is Y+M.
steps(0).
law(sorted(X,steps(X),L),L,[[0,1,2,3,4,5,6,7]]).
chosen(X) :- chosen(Y), ( Y < 4 -> X is Y+1 ; X = Y ).
chosen(1).
law(sorted(X,chosen(X),L),L,[[1,2,3,4]]).
caught(X) :- catch((caught(Y), next(Y,X)),too_large,X=end).
caught(1).
next(end,_) :- !, fail.
next(4,_) :- throw(too_large).
next(Y,X) :- X is Y+1.
law(sorted(X,caught(X),L),L,[[1,2,3,4,end]]).
cut(X) :- !, cut_next(X).
cut(9).
cut_next(X) :- cut(Y), Y < 4, X is Y+1.
cut_next(1).
law(sorted(X,cut(X),L),L,[[1,2,3,4]]).
stops(X) :- stops(Y), Y > 2, throw(stopped(Y)).
stops(X) :- stops(Y), X is Y+1.
stops(1).
law(stops(_),x,throws(stopped(3))).
% Answers with conditions, and conditions met before and after a read.
unknown(2) :- tnot(unknown(2)).
unknown(7).
perhaps(X) :- perhaps(Y), Y < 3, X is Y+1, tnot(unknown(X)).
perhaps(X) :- tnot(unknown(2)), perhaps(Y), Y < 9, X is Y+4.
perhaps(1).
law((findall(X-T,(call_delays(perhaps(X),D),(D==true->T=true;T=undefined)),L0),msort(L0,L)),L,
    [[1-true,2-undefined,3-undefined,5-undefined,6-undefined,7-undefined,9-undefined,10-undefined,
      11-undefined]]).
terms(X) :- terms(Y), member(X,[f(Y,A,A),g(Y)]), term_size(X,S), S < 7.
terms(_).
law((aggregate_all(count,terms(_),N),N>4),ok,[ok]).
word --> word, "ab".
word --> word, "b".
word --> "a".
law((atom_codes(aabbabab,Cs),findall(N,(phrase(word,Cs,R),length(R,N)),Ns),msort(Ns,L)),L,
    [[0,2,4,5,7]]).
law((atom_codes(abbabab,Cs),findall(N,(phrase(word,Cs,R),length(R,N)),Ns),msort(Ns,L)),L,
    [[0,2,4,5,6]]).

% A chain of twice the length costs about twice as much, with the recursion on either side of the
% edge, and also if every step depends on something undefined.
path(X,Y) :- path(X,Z), edge(Z,Y).
path(X,Y) :- edge(X,Y).
unsure :- tnot(unsure).
maybe_path(X,Y) :- maybe_path(X,Z), edge(Z,Y), unsure.
maybe_path(X,Y) :- edge(X,Y), unsure.
hop(X,Y) :- edge(X,Y).
hop(X,Y) :- hop(X,Z), hop(Z,Y), Z =:= X+1.
chain(N) :-
    abolish_all_tables, retractall(edge(_,_)),
    forall(between(1,N,I),(J is I+1,assertz(edge(I,J)))).
work(N,Goal,Work) :-
    chain(N), statistics(inferences,A), aggregate_all(count,Goal,C), statistics(inferences,B),
    C >= N, Work is B-A.
grows(Goal,Factor) :- work(200,Goal,A), work(400,Goal,B), B < Factor*A.
law(grows(path(1,_),3),ok,[ok]).
law(grows(maybe_path(1,_),3),ok,[ok]).
law((work(30,hop(_,_),A),work(60,hop(_,_),B),B<10*A),ok,[ok]).

sorted(X,Goal,L) :- findall(X,Goal,L0), msort(L0,L).

:- initialization((check_laws(table_readers),halt)).
