% Full-list-first argument order, variable identity and retry order.
:- use_module(laws).
:- use_module(library(dialect/sicstus4/lists)).
:- discontiguous law/3.

law(append_length(T,[a,b],N),T-N,[[a,b]-0,[b]-1,[]-2]).
law(append_length(P,T,[a,b],1),P-T,[[a]-[b]]).
law(append_length(_,_,_,-1),x,raises(domain_error(not_less_than_zero,-1))).
law(cons(H,T,[a,b]),H-T,[a-[b]]).
law((head([X,b],H),tail([X,b],T),X==H),T,[[b]]).
law(last(P,L,[a,b]),P-L,[[a]-b]).
law(rev([a,b,c],R),R,[[c,b,a]]).
law(remove_dups([b,a,b,c,a],D),D,[[b,a,c]]).
law((remove_dups([X,Y,X],D),X\==Y),D,[[_A,_B]]).
law(keys_and_values([a-1,b-2],X,Y),X-Y,[[a,b]-[1,2]]).
law(keys_and_values(Pairs,[a,b],[1,2]),Pairs,[[a-1,b-2]]).
law(sumlist([3,-1,5],S),S,[7]).
law((same_length([a,b],Bs,N),length(Bs,N)),N,[2]).
law(same_length([a],[_],x),x,raises(type_error(integer,x))).
law(prefix([a,b],P),P,[[],[a],[a,b]]).
law(proper_prefix([a,b],P),P,[[],[a]]).
law(suffix([a,b],P),P,[[a,b],[b],[]]).
law(proper_suffix([a,b],P),P,[[b],[]]).
law(prefix_length([a,b],P,N),P-N,[[]-0,[a]-1,[a,b]-2]).
law(proper_prefix_length([a,b],P,N),P-N,[[]-0,[a]-1]).
law(suffix_length([a,b],P,N),P-N,[[a,b]-2,[b]-1,[]-0]).
law(proper_suffix_length([a,b],P,N),P-N,[[b]-1,[]-0]).
law(shorter_list(P,[a,b]),P,[[],[_]]).
law(shorter_list([a],[b]),yes,[]).
law(sublist([a,b,c],S,1),S,[[],[b],[b,c]]).
law(sublist([a,b,c],S,N,1),S-N,[[a]-0,[b]-1,[c]-2]).
law(sublist([a,b],S,A,B,C),S-A-B-C,
    [[]-0-0-2,[a]-0-1-1,[a,b]-0-2-0,[]-1-0-1,[b]-1-1-0,[]-2-0-0]).
law(sublist([a,b,c],_,0,2,2),yes,[]).
law(sublist([a,b,c],_,0,-1),x,raises(domain_error(not_less_than_zero,-1))).
law(subseq([a,b],S,T),S-T,[[]-[a,b],[a]-[b],[a,b]-[],[a]-[b],[]-[a,b],[b]-[a],[]-[a,b]]).
law(subseq(S,[a],[b]),S,[[a,b],[a,b],[b,a]]).
law(subseq0([a,b],S),S,[[],[a],[a,b],[a],[],[b],[]]).
law(subseq1([a,b],S),S,[[],[a],[a],[],[b],[]]).
law(subseq1([],S),S,[]).
law(transpose([[a,b],[c,d]],T),T,[[[a,c],[b,d]]]).
law((transpose([[X,Y],[Y,X]],T),T==[[X,Y],[Y,X]]),yes,[yes]).
law(transpose([[],[]],T),T,[[]]).
law(transpose([[1],[2,3]],T),T,[]).
law(transpose([a],_),x,raises(type_error(list,a))).
law(transpose([_],_),x,raises(instantiation_error)).

add_two(X,Y,A,B) :- B is A+X*Y.
add_three(X,Y,Z,A,B) :- B is A+X*Y*Z.
law(scanlist(plus,[1,2,3],0,L),L,[6]).
law(scanlist(add_two,[1,2],[3,4],0,L),L,[11]).
law(scanlist(add_three,[1,2],[3,4],[5,6],0,L),L,[63]).

:- initialization((check_laws(sicstus_lists),halt),main).
