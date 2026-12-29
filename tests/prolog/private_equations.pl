% A fresh local can connect two equations. The field variables and
% any use of the local outside that pair remain observable.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

pair_fields(N,X) :-
    T = pair(K,box(K,X)), T = pair(f(N),box(f(N),N)).
other_way(N,X) :-
    pair(K,box(K,X)) = T, pair(f(N),box(f(N),N)) = T.
middle(N,X) :-
    A is N+1, T = box(K,A), box(A,K) = T, X is K+1.
same_fields(N,X) :- T=pair(A,A), T=pair(N,X).
repeated(N,M) :- T=pair(A,A), T=pair(N,M).
one_more(N,R) :- T=pair(A,A), T=pair(N,N), T=pair(R,R).
public(N,T) :- T=pair(X,X), T=pair(N,N).
other_branch(N,X) :-
    ( N>0 -> T=pair(Y,Y), T=pair(N,X) ; T=other ), X=T.
not_adjacent(N,X) :- T=f(Y), nonvar(T), T=f(N), X=Y.
touches(N,X) :- T=f(N), T=f(X), X=T.
inside(N,X) :- T=pair(X,N), T=pair(T,N).
open_field(N,X) :- T=f(X,N), T=f(g(X),N).
loop(0) :- !.
loop(N) :-
    M is N-1, T=node(K,pair(M,K),leaf(Z)),
    T=node(f(N),pair(Y,f(N)),leaf(Y)), Z=M, loop(M).

law(pair_fields(5,V),V,[5]).
law(other_way(8,V),V,[8]).
law(middle(9,V),V,[11]).
law(repeated(3,3),ok,[ok]).
law(repeated(2,3),ok,[]).
law(same_fields(7,V),V,[7]).
law(one_more(7,V),V,[7]).
law(public(4,T),T,[pair(4,4)]).
law(other_branch(2,V),V,[]).
law(other_branch(0,V),V,[other]).
law(not_adjacent(3,V),V,[3]).
law(touches(3,_),bad,[]).
law((pair_fields(box(X),V), X=bound),V,[box(bound)]).
law((pair_fields(N,V), N==V, var(V)),ok,[ok]).
law((freeze(V,V=3),pair_fields(2,V)),bad,[]).
law((member(N,[1,1,2]),pair_fields(N,V)),V,[1,1,2]).
law((call_cleanup(pair_fields(1,V),C=yes), C==yes),V,[1]).
law((inside(3,X),cyclic_term(X)),ok,[ok]).
law((open_field(3,X),cyclic_term(X)),ok,[ok]).
law(setup_call_cleanup(set_prolog_flag(occurs_check,true),inside(3,_),
                       set_prolog_flag(occurs_check,false)),bad,[]).
law(setup_call_cleanup(set_prolog_flag(occurs_check,true),open_field(3,_),
                       set_prolog_flag(occurs_check,false)),bad,[]).
law(loop(2500),ok,[ok]).
law((between(1,300,I), \+middle(I,_)),I,[]).

:- initialization((check_laws(private_equations),halt)).
