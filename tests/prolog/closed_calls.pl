% Groundness is a property of the current values. A location may be
% writable even when its current content has no free variables.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic noticed/1.
:- discontiguous law/3.

% Either bound must still work when the other spine is open.
law(reverse([a,b,c],Ys),Ys,[[c,b,a]]).
law(reverse(Xs,[a,b,c]),Xs,[[c,b,a]]).
law(reverse([a,b|Xs],[c,b,a]),Xs,[[c]]).
law(reverse([X,X],[a,b]),no,[]).
law(reverse([a|b],_),no,[]).
law((reverse([X],X),cyclic_term(X)),ok,[ok]).
law((dif(X,no),reverse([X,end],Ys),X=yes),Ys,[[end,yes]]).
law((freeze(Y,(copy_term_nat(Y,K),assertz(noticed(K)))),reverse([a,b,c],Y),
     findall(T,retract(noticed(T)),Ts)),Y-Ts,[[c,b,a]-[[_|_]]]).
law((call_cleanup(reverse([a,b,c],_),D=done),D==done),ok,[ok]).
law((findall(N-Xs-Ys,(between(0,4,N),length(Xs,N),reverse(Xs,Ys)),L),
     forall(member(N-X-Y,L),(length(Y,N),reverse(Y,Z),Z==X)),length(L,M)),M,[5]).

% No nonlogical effects in this loop. Each consumed token extends the
% accumulator before the final reversal. The unconsumed suffix is shared.
take([H|T],Acc,Out,Rest) :-
    ( H==stop -> reverse(Acc,Out), Rest=T ; take(T,[H|Acc],Out,Rest) ).
run(Tokens,Out,Rest) :- take(Tokens,[start],Out,Rest).
law(run([x,y,stop,z],Out,Rest),Out-Rest,[[start,x,y]-[z]]).
law(run([x,y],_,_),no,[]).
law((run([X,stop],Out,[]),Out=[start,A],A==X),ok,[ok]).
law((run([X,y,stop],Out,[]),X=bound),Out,[[start,bound,y]]).
law((freeze(Out,(copy_term_nat(Out,K),assertz(noticed(K)))),run([a,stop],Out,[]),
     findall(T,retract(noticed(T)),Ts)),Out-Ts,[[start,a]-[[_|_]]]).

% An input returned from a run keeps its identity. A subsequent write
% to the result changes that very input.
change(T,X) :- setarg(1,T,X).
permanent(T,X) :- nb_setarg(1,T,X).
view(box(X),X).
law((Box=box(cell(1)),view(Box,Cell),change(Cell,2)),Box,[box(cell(2))]).
law((X=pair(one,two),run([X,stop],Out,[]),Out=[_,B],change(B,z)),X,[pair(z,two)]).
law((Box=box(a),view(Box,Old),permanent(Box,b),view(Box,New)),Old-New,[a-b]).
law((X=box(1),run([stop,X],_,[Y]),permanent(Y,3)),X,[box(3)]).

% So does one that a pattern has looked into, or that was compared before.
pick([H|T],K,Out) :- ( H=pair(K,_) -> Out=H ; pick(T,K,Out) ).
law((X=pair(one,two),pick([pair(zero,zero),X],one,Y),change(Y,z)),X,[pair(z,two)]).
last_of([X],Out) :- !, Out=X.
last_of([_|T],Out) :- last_of(T,Out).
law((X=pair(one,two),last_of([a,b,X],Y),change(Y,z)),X,[pair(z,two)]).
looked(pair(a,_),1).
looked(pair(b,_),2).
looked(pair(c,_),3).
looked(pair(d,_),4).
looked(pair(e,_),5).
keep([],_,none).
keep([X|T],N,Out) :- ( looked(X,N) -> Out=X ; keep(T,N,Out) ).
law((X=pair(d,two),keep([pair(a,1),pair(b,2),X],4,Y),change(Y,z)),X,[pair(z,two)]).
rest_after([stop|T],T).
rest_after([H|T],Out) :- H\==stop, rest_after(T,Out).
law((L=[a,b,stop,c,d],rest_after(L,T),change(T,z)),L,[[a,b,stop,z,d]]).

% A later clause might fit only after a permanent change. Its eligibility
% cannot be cached at the time of the earlier answer, even through a call.
inspect(B,one) :- B \= box(2).
inspect(B,two) :- B \= box(1).
through(T,X) :- inspect(T,X).
law((T=..[box,1],through(T,X),permanent(T,2)),X,[one,two]).
law((T=..[box,1],through(T,X),change(T,2)),X,[one]).
classify(X,Result) :- (ground(X) -> Result=closed ; Result=open).
law((T=..[box,X],classify(T,A),var(X),X=2,classify(T,B)),A-B,[open-closed]).
law((T=..[box,1],classify(T,A),change(T,_),classify(T,B)),A-B,[closed-open]).
law((T=box(A),A=f(A),classify(T,Result)),Result,[closed]).
free_or_waiting(X,Result) :- ( attvar(X) -> Result=waiting ; Result=free ).
law(free_or_waiting(_,Result),Result,[free]).
law((freeze(X,true),free_or_waiting(X,Result)),Result,[waiting]).

:- initialization((check_laws(closed_calls),halt)).
