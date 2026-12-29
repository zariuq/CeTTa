% Retain complete answers in order, even when a later answer has to
% carry variables, a conditional proof, a delayed goal or a cycle.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(wfs)).
:- discontiguous law/3.
:- dynamic event/1.

numbers(N, L, R) :- findall(I,between(1,N,I),L,R).
serial([], N, N).
serial([I|L], I, N) :- J is I+1, serial(L, J, N).
size(N) :- member(N,[1,7,8,9,23,24,25,55,56,57,119,120,121,247,248,249,
                     255,256,257,503,504,505,759,760,761,2049]).
law((forall(size(N),(numbers(N,L,[]), M is N+1, serial(L,1,M),length(L,N))),
     findall(Y,size(Y),Sizes),length(Sizes,K)),K,[26]).
law(numbers(0,L,[end]),L,[[end]]).
law((numbers(0,L,T),L==T,var(T)),yes,[yes]).
law((numbers(508,L,T),garbage_collect,length(P,508),append(P,T,L),
     serial(P,1,509),var(T),T=[done],last(L,Last)),Last,[done]).
law((numbers(504,L,tail),numlist(1,504,P),append(P,tail,S),L==S),yes,[yes]).
law((numbers(255,L,L),cyclic_term(L),L=[1,2|_]),yes,[yes]).
law((numlist(1,760,L),numbers(760,L,[])),yes,[yes]).
law((numlist(1,759,L),numbers(760,L,[])),no,[]).
law((findall(X,(between(1,100,_),member(X,[-1,255,511,0,256,17,17])),L),
     garbage_collect, length(L,700), nth1(694,L,A), nth1(695,L,B), nth1(696,L,C),
     nth1(697,L,D), nth1(698,L,E), nth1(699,L,F), nth1(700,L,G)),
    [A,B,C,D,E,F,G],[[-1,255,511,0,256,17,17]]).
law(findall(X,member(X,[same,same,0,-1,same,'[]',[],a]),L),L,
    [[same,same,0,-1,same,'[]',[],a]]).
law((T=[-4611686018427387904,4611686018427387903,4611686018427387904,
        -4611686018427387905,9223372036854775808,1.0,1,"text",x],
     findall(X,member(X,T),L),T==L),yes,[yes]).

row(ok).
row(1).
row(ok).
row(-2).
law(findall(X,row(X),L),L,[[ok,1,ok,-2]]).
law(bagof(X,row(X),L),L,[[ok,1,ok,-2]]).
law(setof(X,row(X),L),L,[[-2,1,ok]]).
law(bagof(_,fail,_),no,[]).
law(findall(K-L,bagof(Y,(member(K,[a,b]),row(Y)),L),Rows),Rows,
    [[a-[ok,1,ok,-2],b-[ok,1,ok,-2]]]).
law(bagof(Y,(member(K,[a,b]),row(Y)),L),K-L,[a-[ok,1,ok,-2],b-[ok,1,ok,-2]]).

mixed(1).
mixed(box(A,A)).
mixed(box(B,B)).
mixed(3).
law((findall(X,mixed(X),[1,box(A,B),box(C,D),3]),A==B,C==D,A\==C),yes,[yes]).
law((findall(X,(between(1,504,X);X=f(X);X=last),L),numlist(1,504,H),
     append(H,[C,last],L),garbage_collect,C=f(C),cyclic_term(C)),yes,[yes]).
law((findall(X,(between(1,300,X);dif(X,ban);X=end),L),numlist(1,300,H),
     append(H,[D,end],L),garbage_collect,\+D=ban,D=ok),D,[ok]).
law((freeze(T,assertz(event(tail))),numbers(257,L,T),var(T),garbage_collect,
     T=[end],length(L,N),findall(E,retract(event(E)),Es)),N-Es,[258-[tail]]).
law((freeze(L,assertz(event(list))),numbers(257,L,[]),length(L,N),
     findall(E,retract(event(E)),Es)),N-Es,[257-[list]]).
law((findall(ok,undefined,L),call_delays(findall(ok,undefined,Q),D)),L-Q-D,[[ok]-[ok]-true]).
law((findall(X,(X=a;call_delays(undefined,X);X=b),L),
     L=[a,Mid,b],Mid\==true),yes,[yes]).
law((findall(X,(between(1,504,X);garbage_collect,fail;X=end),L),
     length(L,K),last(L,Z)),K-Z,[505-end]).
law((catch(findall(I,(between(1,1024,I);throw(stopped)),_),stopped,true),
     garbage_collect,numbers(2,L,[])),L,[[1,2]]).
law((findall(T,(between(1,9,X),findall(Y,between(1,X,Y),L),last(L,T)),Xs),
     garbage_collect),Xs,[[1,2,3,4,5,6,7,8,9]]).
law((findall(L,(between(1,16,I),numbers(I,L,[])),Ls),garbage_collect,
     length(Ls,N),last(Ls,T),serial(T,1,M)),N-M,[16-17]).
law((numbers(257,L,[]),nth1(249,L,X),setarg(1,L,zero),L=[Y|_]),Y-X,[zero-249]).
law((numbers(509,L,[]),append(P,T,L),length(P,504),!,nb_setarg(1,T,new),garbage_collect,
     nth1(505,L,X)),X,[new]).
law((numbers(509,L,[]),(setarg(1,L,zero),fail;true),L=[X|_]),X,[1]).
law((numbers(257,L,[]),nb_setval(saved,L),setarg(1,L,changed),nb_getval(saved,S),
     S=[X|_],nb_delete(saved)),X,[1]).

:- initialization((check_laws(retained_lists),halt)).
