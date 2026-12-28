% The answer store can be inspected without re-entering the producer.
:- use_module(laws).
:- use_module(library(tables)).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- use_module(library(dialect/hprolog)).
:- discontiguous law/3.
:- dynamic visited/1.
:- table pair/2,maybe/0,price/2,short(+,min,+),open/1.
pair(X,Y) :- assertz(visited(X)),member(X-Y,[a-1,a-2,b-2]).
maybe :- tnot(maybe).
price(a,1).
price(b,2) :- maybe.
price(c,3) :- tnot(maybe).
short(a,4,b).
short(a,1,b).
open(X) :- dif(X,forbidden).

prepare :-
    abolish_all_tables, retractall(visited(_)),
    findall(_, (pair(a,_);pair(_,_);pair(a,2);price(_,_);short(_,_,_)), _).

law(( prepare,get_call(pair(a,X),T,S), S==ret(X), is_trie(T),
      findall(X,get_returns(T,S),Xs),msort(Xs,Values),
      findall(Y,get_returns_for_call(pair(a,_),pair(a,Y)),Ys),msort(Ys,Values),
      findall(V,visited(V),Visits) ), Values-Visits, [[1,2]-[a,_,a]]).
law(( prepare, get_call(pair(X,X),_,_) ),x,[]).
law(( prepare, get_call(pair(a,1),_,_) ),x,[]).
law(( prepare, get_call(pair(a,2),_,R) ),R,[ret]).
law(( prepare, findall(T,get_calls(pair(a,_),T,_),Ts),length(Ts,N) ), N,[3]).
law(( prepare, get_call(pair(_,_),T,_), '$tbl_table_status'(T,complete,user:pair(X,Y),Key),
      Key==ret(X,Y), trie_property(T,value_count(3)),
      trie_lookup(T,ret(b,2),_), \+trie_lookup(T,ret(b,1),_),
      findall(A-B,trie_gen(T,ret(A,B),_),Pairs),msort(Pairs,Ordered) ),
    Ordered,[[a-1,a-2,b-2]]).
law(( prepare, get_call(pair(a,_),T,_),once(get_returns(T,K,Node)),integer(Node),
      garbage_collect,trie_term(Node,Value),K==Value ),x,[x]).
law(( prepare, get_call(price(_,_),T,_),
      findall(K-V,get_returns_and_tvs(T,K,V),TVs),sort(TVs,Sorted) ),
    Sorted,[[ret(a,1)-t,ret(b,2)-u,ret(c,3)-u]]).
law(( prepare,get_call(price(_,_),T,_),
      findall(K-D,get_returns_and_dls(T,K,D),DLs),sort(DLs,Sorted) ),
    Sorted,[[ret(a,1)-[],ret(b,2)-[[maybe]],ret(c,3)-[[tnot(maybe)]]]]).
law(( prepare,get_residual(price(b,2),D) ),D,[[maybe]]).
law(( prepare,get_call(short(X,Y,Z),T,S),S==ret(X,Z,Y),get_returns(T,S) ),
    [X,Y,Z],[[a,1,b]]).
law(( prepare,abolish_table_call(pair(a,_)),\+get_call(pair(a,_),_,_),
      get_call(price(_,_),_,_) ),x,[x]).
law(( prepare,tfindall(X,(member(X,[a,a]),maybe),L) ),L,[[a,a]]).
law(get_returns(wrong,_), x,raises(type_error(trie,wrong))).
law(( open(_), get_call(open(_),T,S), get_returns(T,S), S=ret(V),
      garbage_collect, attvar(V), \+(V=forbidden), V=ok ), x,[x]).

% Identity-based operations leave distinct open variables distinct.
law(( list_difference_eq([X,Y,X],[X],Rest), Rest==[Y], X\==Y ),x,[x]).
law(( intersect_eq([b,a,a,c],[a,a,b],S),chr_delete(S,a,V) ),S-V,[[b,a,a]-[b]]).
law(( substitute_eq(X,[X,Y,X],a,Z), Z==[a,Y,a], X\==Y ),x,[x]).
law(( empty_ds(T),put_ds(k,T,v,U),get_ds(k,U,v),ds_to_list(U,L) ),L,[[k-v]]).
law(( sublist(S,[a,b]) ),S,[[a,b],[b],[],[a]]).
law(( split_at(2,[a,b,c],X,Y),drop(2,[a,b,c],Y),take(2,[a,b,c],X) ),X-Y,[[a,b]-[c]]).
law(take(3,[a,b],_),x,[]).
law((or_list([1,4,0],N),max_go_list([foo,b,c],M)),N-M,[5-foo]).

:- initialization((check_laws(table_views),halt),main).
