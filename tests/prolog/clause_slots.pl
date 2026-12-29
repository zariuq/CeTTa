% A binding position is a view of the same freshly renamed clause.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic row/2, token/0.
:- discontiguous law/3.

law((assertz(token,R),'$clause'(token,true,R,L),erase(R)),L,[[]]).
law((assertz(row(a,b),R),'$clause'(H,B,R,L),erase(R)),H-B-L,[row(a,b)-true-[0=_,1=_]]).
law((assertz(row(a,b),R),'$clause'(_,_,R,[0=x,1=y]),clause(H,_,R),erase(R)),H,[row(a,b)]).
law((assertz(row(X,X),R),'$clause'(H,_,R,L),erase(R)),H-L,[row(A,A)-[0=A,1=_]]).
law((assertz(row(f(X,_),X),R),'$clause'(H,_,R,L),erase(R)),H-L,
    [row(f(A,_),A)-[0=_,1=_,2=A]]).
law((assertz(row(f(A,B),g(B,A)),R),'$clause'(H,_,R,L),erase(R)),H-L,
    [row(f(X,Y),g(Y,X))-[0=_,1=_,2=X,3=Y]]).
law((assertz((row(A,B):-left(A,C,_),right(C,B)),R),
     '$clause'(H,G,R,L),erase(R)),H-G-L,
    [row(X,Y)-(left(X,Z,_),right(Z,Y))-[0=X,1=Y,2=Z]]).
law((assertz((row(A,B):-left(A,C,_),right(C,B)),R),
     '$clause'(row(a,b),G,R,[0=a,1=b,2=c]),erase(R)),G,[(left(a,c,_),right(c,b))]).
law((assertz(row(A,A),R),'$clause'(row(X,_),_,R,L),
     garbage_collect,'$clause'(row(Y,_),_,R,M),X\==Y,erase(R)),X-Y-L-M,
    [U-V-[0=U,1=_]-[0=V,1=_]]).
law((assertz(row(a,b),R),\+ '$clause'(row(b,a),_,R,_),\+ '$clause'(_,_,R,[]),
     \+ '$clause'(_,_,R,[1=_,0=_]),erase(R)),ok,[ok]).
law((assertz(row(first,_),A),assertz(row(second,_),B),
     findall(T-S,('$clause'(row(T,V),true,_,S),garbage_collect,S=[0=_,1=V]),Rows),
     erase(A),erase(B)),Rows,[[first-[0=_,1=_],second-[0=_,1=_]]]).
law((assertz(row(_,_),R),transaction((erase(R),transaction_updates([erased(R)]),
     '$clause'(row(P,Q),true,R,[0=P,1=Q]))),\+clause(_,_,R)),ok,[ok]).
law((transaction((assertz(row(X,X),A),transaction_updates([assertz(A)]),
     '$clause'(row(T,T),true,A,[0=T,1=_]),garbage_collect)),erase(A)),ok,[ok]).
law('$clause'(_,_,bad,_),x,raises(type_error(db_reference,bad))).
law('$clause'(_,_,_,_),x,raises(instantiation_error)).

% An erased reference retains its readable syntax, independently of
% postings, rollback or any later insertion of a similar clause.
law((assertz((row(X,Y):-left(Y,T),right(T,X)),A),
     clause(row(_,_),_,B),erase(A),garbage_collect_clauses,
     assertz(row(replacement,1),C),garbage_collect,garbage_collect_clauses,
     '$clause'(H,G,A,S),'$clause'(P,Q,B,U),H\==P,\+clause(_,_,A),
     \+erase(B),clause(row(replacement,1),true,C),erase(C)),H-G-S-P-Q-U,
    [row(V,W)-(left(W,Z),right(Z,V))-[0=V,1=W,2=Z]-
     row(I,J)-(left(J,K),right(K,I))-[0=I,1=J,2=K]]).
law((\+transaction((assertz(row(a,b),R),nb_setval(saved_row,R),fail)),
     nb_getval(saved_row,Ref),nb_delete(saved_row),
     garbage_collect_clauses,garbage_collect,\+clause(_,_,Ref),\+row(a,b),
     '$clause'(H,true,Ref,V)),H-V,[row(a,b)-[0=_,1=_]]).
law((assertz(row(retry,1),A),assertz(row(retry,2),B),
     findall(Y,(clause(row(retry,Y),true,Q),
                (Y=1->erase(B),garbage_collect_clauses;true),
                '$clause'(row(retry,Y),true,Q,_)),Ys),
     erase(A),garbage_collect_clauses,'$clause'(row(retry,2),true,B,_)),Ys,[[1,2]]).
law((assertz(row(anon,1),R),\+ '$clause'(missing_slot_module:_,_,R,_),
     \+ current_module(missing_slot_module),erase(R),garbage_collect_clauses,
     '$clause'(M:row(anon,1),true,R,_)),M,[user]).
law((assertz(row(inner,a),A),assertz(row(outer,A),B),erase(A),erase(B),
     garbage_collect_clauses,garbage_collect,garbage_collect_clauses,
     '$clause'(row(outer,Q),true,B,_),Q==A,'$clause'(row(inner,a),true,Q,_)),ok,[ok]).
law((assertz(row(large,1),R),
     forall(between(1,2700,_),clause(row(large,1),true,_)),
     erase(R),garbage_collect,garbage_collect_clauses,
     '$clause'(row(large,1),true,R,_)),ok,[ok]).

:- initialization((check_laws(clause_slots),halt)).
