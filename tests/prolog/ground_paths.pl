% The database can share closed syntax. Its occurrences, references,
% entry generations and the cells supplied to a reader stay distinct.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.
:- dynamic stored/2.

sample([a,[b,[c,[stop]]]]).
reset(T,A,B) :-
    retractall(stored(_,_)), sample(T), assertz(stored(a,T),A), assertz(stored(b,T),B).
different_paths(X,Y) :-
    X==Y, \+same_term(X,Y), X=[_|P], Y=[_|Q], \+same_term(P,Q),
    P=[L], Q=[R], \+same_term(L,R).

law((reset(_,A,B), A\==B, stored(a,X),stored(b,Y),different_paths(X,Y)),yes,[yes]).
law((reset(_,A,B), clause(stored(a,X),true,A),clause(stored(b,Y),true,B),
     different_paths(X,Y)),yes,[yes]).
law((reset(T,A,B),asserta(stored(a,T),C),erase(A),garbage_collect_clauses,
     clause(stored(a,T),true,C),clause(stored(b,T),true,B),findall(K,stored(K,T),Ks)),
    Ks,[[a,b]]).
law((reset(T,_,B),findall(K,(stored(K,T),
     ( K=a -> erase(B),assertz(stored(c,T)),garbage_collect_clauses,garbage_collect
     ; true )),Before),findall(K,stored(K,T),After)),Before-After,[[a,b]-[a,c]]).
law((reset(T,_,_),\+transaction((retract(stored(a,T)),assertz(stored(d,T)),fail)),
     garbage_collect_clauses,findall(K,stored(K,T),L)),L,[[a,b]]).
law((reset(T,_,_),snapshot((asserta(stored(d,T)),findall(K,stored(K,T),Inside))),
     findall(K,stored(K,T),Outside)),Inside-Outside,[[d,a,b]-[a,b]]).

% Each word can have the continuing path on either side. Its name,
% its side and the other child all matter.
law((reset(T,_,_), assertz(stored(c,p(x,q(y,r(z,T))))),
     assertz(stored(d,p(x,q(y,r(T,z))))),assertz(stored(e,p(x,q(y,s(z,T))))),
     findall(K,stored(K,p(x,q(y,r(z,T)))),L)),L,[[c]]).
law((reset(T,_,_), assertz(stored(branch,p(T,T))),stored(branch,p(U,V)),
     U==T,V==T),yes,[yes]).
law((reset(_,_,_), assertz(stored(open,[a,[b,[c,[X,X]]]])),
     stored(open,[a,[b,[c,[P,Q]]]]),var(P),P==Q),yes,[yes]).
law((reset(_,_,_), assertz(stored(number,[a,[b,[c,[12]]]])),
     stored(number,[a,[b,[c,[X]]]])),X,[12]).

path(0,stop) :- !.
path(N,p(left,R)) :- M is N-1,path(M,R).
law((member(N,[2,3,4,62,63,64,65,257]),retractall(stored(_,_)),path(N,T),
     assertz(stored(a,T)),assertz(stored(b,T)),stored(b,U),T==U),
    N,[2,3,4,62,63,64,65,257]).
% More distinct paths than there are suggestions. Eviction changes
% only reuse, including when a later collection builds a new store.
fill :-
    retractall(stored(_,_)),
    forall(between(1,2100,I),(atom_concat(n,I,K),assertz(stored(K,[x,[K,[end]]])))).
law((fill,findall(K,(stored(K,[x,[V,[end]]]),K\==V),Bad),
     forall(between(1,1600,I),(atom_concat(n,I,K),retractall(stored(K,_)))),
     garbage_collect_clauses,garbage_collect,findall(K,stored(K,[x,[K,[end]]]),Keys),
     length(Keys,N)),Bad-N,[[]-500]).

:- initialization((check_laws(ground_paths),halt)).
