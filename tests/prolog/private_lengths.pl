% The outer bag sees only a length. It restores bindings before the
% next alternative, but each effect of the generator must still occur.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic seen/1.
:- discontiguous law/3.

law(findall(N,(findall(f(I),between(1,9,I),L),length(L,N)),Ns),Ns,[[9]]).
law(findall(N,(findall(x,fail,L),length(L,N)),Ns),Ns,[[0]]).
law(findall(N,(findall(I,between(1,257,I),L),length(L,N)),Ns),Ns,[[257]]).
law(findall(N,(findall(X,(X=a;X=a;X=x(2);X=x(2)),L),length(L,N)),Ns),Ns,[[4]]).
law(findall(N,(findall(X,(X=x(1);X=2;X=x(3)),L),length(L,N)),Ns),Ns,[[3]]).
law(findall(N,(findall(X,(X=x(1);X=1.5;X=[]),L),length(L,N)),Ns),Ns,[[3]]).
law(findall(N,(findall(X,(X=x(1);X=x(_);X=x(2)),L),length(L,N)),Ns),Ns,[[3]]).
law(findall(N,(findall(X,(X=f(7);X=g(X)),L),length(L,N)),Ns),Ns,[[2]]).
law(findall(N,(findall(X,(X=f(7);dif(X,ban)),L),length(L,N)),Ns),Ns,[[2]]).
law(findall(N,(findall([I,[I]],(between(1,80,I),garbage_collect),L),length(L,N)),Ns),
    Ns,[[80]]).
law((findall(N,(findall(f(I),(member(I,[1,2,2]),assertz(seen(I))),L),length(L,N)),Ns),
     findall(Y,retract(seen(Y)),Ys)),Ns-Ys,[[3]-[1,2,2]]).
law((catch(findall(N,(findall(f(I),(I=1;throw(stop)),L),length(L,N)),_),stop,R=stopped),
     var(L),var(N)),R,[stopped]).
law((findall(N,(findall(f(I),between(1,3,I),L),length(L,N)),Ns),var(L),var(N)),
    Ns,[[3]]).
law(findall(N,(member(K,[0,3,1]),findall(f(I),between(1,K,I),L),length(L,N)),Ns),
    Ns,[[0,3,1]]).
law(findall(N,(findall(X,(X=a;X=f(2)),L),length(L,N);N=next),Ns),Ns,[[2,next]]).

% The visible list, an extra reader, a delayed binding, a fixed length,
% aliasing and a supplied suffix all require their ordinary behavior.
law(findall(N-L,(findall(f(I),between(1,2,I),L),length(L,N)),Ns),Ns,
    [[2-[f(1),f(2)]]]).
law(findall(N,(findall(f(I),between(1,2,I),L),length(L,N),L=[f(2),f(1)]),Ns),Ns,[[]]).
law(findall(N,(findall(f(I),between(1,2,I),L),length(L,N),L=[f(1),f(2)]),Ns),Ns,[[2]]).
law((freeze(L,assertz(seen(L))),findall(N,(findall(f(7),true,L),length(L,N)),Ns),
     findall(V,retract(seen(V)),Seen)),Ns-Seen,[[1]-[[f(7)]]]).
law((freeze(N,assertz(seen(L-N))),findall(N,(findall(f(7),true,L),length(L,N)),Ns),
     findall(V,retract(seen(V)),Seen)),Ns-Seen,[[1]-[[f(7)]-1]]).
law(findall(N,(findall(f(1),true,[_]),length([_],N)),Ns),Ns,[[1]]).
law(findall(2,(findall(f(1),true,L),length(L,2)),Ns),Ns,[[]]).
law(findall(N,(findall(f(1),true,L,[end]),length(L,N)),Ns),Ns,[[2]]).
law(findall(N,(setof(f(I),member(I,[1,1]),L),length(L,N)),Ns),Ns,[[1]]).
law(findall(N,(bagof(f(I),member(I,[1,1]),L),length(L,N)),Ns),Ns,[[2]]).
law(findall(N,(findall(f(1),true,N),length(N,N)),_),no,raises(type_error(integer,[f(1)]))).

:- initialization((check_laws(private_lengths),halt)).
