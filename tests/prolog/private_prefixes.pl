% Finished spans stay private until the last suffix is known.
% The compound branch builds two cells. The ordinary branch can fill
% its own tail directly. Only the latter is a scalar list segment.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic noticed/1.
:- discontiguous law/3.

set_first(T,V) :- setarg(1,T,V).
stream([], []).
stream([pair|Xs], [a,b|Ys]) :- !, stream(Xs,Ys).
stream([stop|Xs], Xs) :- !.
stream([skip|Xs], Ys) :- !, stream(Xs,Ys).
stream([reject|_], _) :- !, fail.
stream([toss|_], _) :- !, throw(stopped).
stream([99991|_], _) :- !, fail.
stream([199991|_], _) :- !, throw(stopped).
stream([X|Xs], [X|Ys]) :- stream(Xs,Ys).

segment(N,T,L) :- numlist(1,N,Xs), append(Xs,T,L).
after_cells(0,T,T) :- !.
after_cells(N,[_|Xs],T) :- M is N-1, after_cells(M,Xs,T).
keeps(N) :- numlist(1,N,Xs), stream(Xs,Ys), Ys==Xs.
law(forall(member(N,[1,7,8,255,256,257,1000,4097,8201]),keeps(N)),yes,[yes]).
law((segment(4097,[skip,-1,same,same,pair,skip,1],L),stream(L,R),after_cells(4097,R,T)),
    T,[[-1,same,same,a,b,1]]).
law((segment(4097,[stop|S],L),S=[hold,9],stream(L,R),garbage_collect,
     after_cells(4097,R,T),same_term(S,T),set_first(T,changed)),S,[[changed,9]]).
law((segment(4097,[stop|bar],L),stream(L,R),after_cells(4097,R,T)),T,[bar]).
law((segment(4097,[stop|T],L),stream(L,R),after_cells(4097,R,S),S==T,T=[a]),S,[[a]]).
law((segment(4097,[g(X),f(X),[],1.5],L),stream(L,R),after_cells(4097,R,T),X=k),
    T,[[g(k),f(k),[],1.5]]).
law((segment(4097,[X],L),stream(L,R),after_cells(4097,R,T)),X-T,[pair-[a,b]]).
law((segment(4097,[reject],L),stream(L,_)),no,[]).
law((segment(4097,[toss],L),stream(L,_)),no,throws(stopped)).
law((numlist(95000,99991,L),stream(L,_)),no,[]).
law((numlist(195000,199991,L),catch(stream(L,R),stopped,var(R)),stream([new],R)),R,[[new]]).
law((segment(4097,[toss],L),catch(stream(L,R),stopped,var(R)),stream([ok],R)),R,[[ok]]).
law((segment(4097,[reject],L), (stream(L,R) ; stream([again],R))),R,[[again]]).
law((numlist(1,4097,L),stream(L,R),set_first(R,changed),R=[changed|_],L=[1|_]),yes,[yes]).
law((numlist(1,4097,L),stream(L,R), (set_first(R,x),fail ; garbage_collect),R==L),yes,[yes]).
law((numlist(1,4097,L),stream(L,[wrong|_])),no,[]).
law((numlist(1,4097,L),freeze(Y,(Y=[H|T],var(T),assertz(noticed(H)))),stream(L,Y),
     findall(X,retract(noticed(X)),Seen)),Seen,[[1]]).
law((numlist(1,4097,L),findall(K,(member(K,[a,b,a]),stream(L,R),R==L),Ks)),Ks,[[a,b,a]]).

:- initialization((check_laws(private_prefixes),halt)).
