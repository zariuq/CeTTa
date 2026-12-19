:- module(assoc, [empty_assoc/1, get_assoc/3, put_assoc/4, gen_assoc/3,
                  assoc_to_list/2, list_to_assoc/2]).

% A persistent AVL tree. Updating a binding shares the unaffected branch.
empty_assoc(t).
get_assoc(Key, node(K,V,_,L,R), Value) :-
    compare(Order, Key, K),
    ( Order == (=) -> Value = V
    ; Order == (<) -> get_assoc(Key,L,Value)
    ; get_assoc(Key,R,Value) ).

height(t, 0).
height(node(_,_,H,_,_), H).
node(K,V,L,R, node(K,V,H,L,R)) :-
    height(L,A), height(R,B), H is max(A,B)+1.

put_assoc(Key, t, Value, node(Key,Value,1,t,t)).
put_assoc(Key, node(K,V,H,L,R), Value, Tree) :-
    compare(Order, Key, K),
    ( Order == (=) -> Tree = node(K,Value,H,L,R)
    ; Order == (<) -> put_assoc(Key,L,Value,X), balance(K,V,X,R,Tree)
    ; put_assoc(Key,R,Value,X), balance(K,V,L,X,Tree) ).

balance(K,V,L,R,Tree) :-
    height(L,A), height(R,B),
    ( A > B+1 ->
        L = node(P,U,_,LL,LR), height(LL,C), height(LR,D),
        ( C >= D -> node(K,V,LR,R,T), node(P,U,LL,T,Tree)
        ; LR = node(Q,W,_,M,N), node(P,U,LL,M,X), node(K,V,N,R,Y),
          node(Q,W,X,Y,Tree) )
    ; B > A+1 ->
        R = node(P,U,_,RL,RR), height(RL,C), height(RR,D),
        ( D >= C -> node(K,V,L,RL,T), node(P,U,T,RR,Tree)
        ; RL = node(Q,W,_,M,N), node(K,V,L,M,X), node(P,U,N,RR,Y),
          node(Q,W,X,Y,Tree) )
    ; node(K,V,L,R,Tree) ).

gen_assoc(K, node(A,B,_,L,R), V) :-
    ( gen_assoc(K,L,V) ; K=A, V=B ; gen_assoc(K,R,V) ).
assoc_to_list(Tree, List) :- pairs(Tree, List, []).
pairs(t, X, X).
pairs(node(K,V,_,L,R), X, Z) :- pairs(L, X, [K-V|Y]), pairs(R, Y, Z).
list_to_assoc(List, Tree) :- insert_all(List, t, Tree).
insert_all([], Tree, Tree).
insert_all([K-V|Xs], T, Tree) :-
    ( get_assoc(K,T,_) -> throw(error(domain_error(unique_key,K),_))
    ; put_assoc(K,T,V,U), insert_all(Xs,U,Tree) ).
