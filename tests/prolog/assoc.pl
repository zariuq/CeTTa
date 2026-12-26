/* library(assoc): trees with keys, the shapes that updates give them, and arguments that are no
 * tree. */
:- use_module(laws).
:- use_module(library(assoc)).
:- discontiguous law/3.

inserted([], T, T).
inserted([K|Ks], T0, T) :- put_assoc(K, T0, v(K), T1), inserted(Ks, T1, T).
deleted([], T, T).
deleted([K|Ks], T0, T) :- del_assoc(K, T0, v(K), T1), deleted(Ks, T1, T).
squares(N, T) :- findall(K-V, ( between(1, N, K), V is K*K ), L), list_to_assoc(L, T).
/* The keys in the order of the tree, each node as [Lean, Left, Key, Right]. */
shape(t, -) :- !.
shape(t(K,_,B,L,R), [B,X,K,Y]) :- shape(L, X), shape(R, Y).
grown(Ks, S) :- inserted(Ks, t, T), shape(T, S).
cut(Ks, Gone, S) :- inserted(Ks, t, T0), deleted(Gone, T0, T), shape(T, S).
double(X, Y) :- Y is 2*X.
small(X) :- X < 10.

/* Every way to turn a side that has become too high, by insertions and by deletions. */
law(grown([1], S), S, [[-,-,1,-]]).
law(grown([1,2,3], S), S, [[-,[-,-,1,-],2,[-,-,3,-]]]).
law(grown([3,2,1], S), S, [[-,[-,-,1,-],2,[-,-,3,-]]]).
law(grown([1,3,2], S), S, [[-,[-,-,1,-],2,[-,-,3,-]]]).
law(grown([3,1,2], S), S, [[-,[-,-,1,-],2,[-,-,3,-]]]).
law(grown([4,2,6,1,3,0], S), S, [[-,[<,[-,-,0,-],1,-],2,[-,[-,-,3,-],4,[-,-,6,-]]]]).
law(grown([2,1,4,3,5,6], S), S, [[-,[-,[-,-,1,-],2,[-,-,3,-]],4,[>,-,5,[-,-,6,-]]]]).
law(grown([5,2,6,1,3,4], S), S, [[-,[<,[-,-,1,-],2,-],3,[-,[-,-,4,-],5,[-,-,6,-]]]]).
law(grown([2,1,5,6,4,3], S), S, [[-,[-,[-,-,1,-],2,[-,-,3,-]],4,[>,-,5,[-,-,6,-]]]]).
law(grown([1,2,3,4,5,6,7,8,9], S), S,
    [[>,[-,[-,-,1,-],2,[-,-,3,-]],4,[>,[-,-,5,-],6,[-,[-,-,7,-],8,[-,-,9,-]]]]]).
law(cut([1,2,3,4,5,6,7,8,9], [1,2], S), S,
    [[-,[-,[-,-,3,-],4,[-,-,5,-]],6,[-,[-,-,7,-],8,[-,-,9,-]]]]).
law(cut([1,2,3,4,5,6,7,8,9], [4], S), S,
    [[>,[-,[-,-,1,-],2,[-,-,3,-]],5,[<,[>,-,6,[-,-,7,-]],8,[-,-,9,-]]]]).
law(cut([1,2,3,4,5,6,7,8,9], [9,8,7], S), S,
    [[-,[-,[-,-,1,-],2,[-,-,3,-]],4,[<,[-,-,5,-],6,-]]]).
law(cut([4,2,6,1,3,5,7], [4], S), S, [[-,[<,[-,-,1,-],2,-],3,[-,[-,-,5,-],6,[-,-,7,-]]]]).
law(cut([3,2,5,1,4,6], [3], S), S, [[>,[-,-,1,-],2,[-,[-,-,4,-],5,[-,-,6,-]]]]).
law(cut([5,2,6,1,3,4], [6], S), S, [[-,[<,[-,-,1,-],2,-],3,[<,[-,-,4,-],5,-]]]).
law(cut([2,1,4,3,5], [1], S), S, [[<,[>,-,2,[-,-,3,-]],4,[-,-,5,-]]]).
law(cut([4,2,5,1,3], [5], S), S, [[>,[-,-,1,-],2,[<,[-,-,3,-],4,-]]]).
law(( squares(3, T0), del_min_assoc(T0, K, V, T), shape(T, S) ), K-V-S, [1-1-[>,-,2,[-,-,3,-]]]).
law(( squares(3, T0), del_max_assoc(T0, K, V, T), shape(T, S) ), K-V-S, [3-9-[<,[-,-,1,-],2,-]]).
law(( squares(3, T), del_min_assoc(3, T, _, _) ), ok, []).
law(del_max_assoc(other, _, _, _), ok, []).
law(once(del_min_assoc(T, k, v, R)), T-R, [t(k,v,_,t,A)-A]).
law(once(del_max_assoc(T, k, v, R)), T-R, [t(k,v,_,A,t)-A]).
/* A tree made of a list. */
law(( squares(4, T), shape(T, S) ), S, [[<,[<,[-,-,1,-],2,-],3,[-,-,4,-]]]).
law(( squares(7, T), shape(T, S) ), S,
    [[-,[-,[-,-,1,-],2,[-,-,3,-]],4,[-,[-,-,5,-],6,[-,-,7,-]]]]).
law(( squares(10, T), shape(T, S) ), S,
    [[-,[-,[<,[-,-,1,-],2,-],3,[<,[-,-,4,-],5,-]],6,[<,[<,[-,-,7,-],8,-],9,[-,-,10,-]]]]).
law(ord_list_to_assoc([a-1,b-2], T), T, [t(b,2,<,t(a,1,-,t,t),t)]).
law(list_to_assoc([], T), T, [t]).
law(( list_to_assoc([c-1,a-2,b-3], T), assoc_to_list(T, L) ), L, [[a-2,b-3,c-1]]).

/* Keys and values. */
law(( put_assoc(a, t, 1, T0), put_assoc(a, T0, 2, T) ), T, [t(a,2,-,t,t)]).
law(( squares(10, T), member(K, [1,7,10,0,11,7.0,_]), get_assoc(K, T, V) ), K-V,
    [1-1,7-49,10-100]).
law(( put_assoc(K, t, 1, T), get_assoc(K, T, X) ), X, [1]).
law(( list_to_assoc([a-A,b-B], T), get_assoc(a, T, 1), get_assoc(b, T, A) ), A-B, [1-1]).
law(( squares(10, T0), get_assoc(3, T0, V, T, new), get_assoc(3, T, W) ), V-W, [9-new]).
law(( squares(10, T), get_assoc(11, T, _, _, new) ), yes, []).
law(( squares(1, T0), del_assoc(1, T0, V, T) ), V-T, [1-t]).
law(( squares(9, T), del_assoc(0, T, _, _) ), yes, []).
law(( squares(1, T), del_assoc(1, T, 2, _) ), yes, []).
law(( squares(9, T), min_assoc(T, K, V), max_assoc(T, L, W) ), [K,V,L,W], [[1,1,9,81]]).
law(( member(G, [min_assoc(t,_,_), max_assoc(t,_,_), del_min_assoc(t,_,_,_),
                 del_max_assoc(t,_,_,_)]), call(G) ), G, []).
law(( squares(4, T), gen_assoc(K, T, V) ), K-V, [1-1,2-4,3-9,4-16]).
law(( squares(4, T), gen_assoc(K, T, 9) ), K, [3]).
law(( list_to_assoc([f(1,a)-x,f(2,b)-y,g(1)-z], T), gen_assoc(f(X,_), T, V) ), X-V, [1-x,2-y]).
law(( squares(3, T), assoc_to_list(T, L), assoc_to_keys(T, K), assoc_to_values(T, V) ), L+K+V,
    [[1-1,2-4,3-9]+[1,2,3]+[1,4,9]]).
law(( squares(4, T0), map_assoc(double, T0, T), assoc_to_values(T, L) ), L, [[2,8,18,32]]).
law(( member(N, [0,3,4]), squares(N, T), map_assoc(small, T) ), N, [0,3]).

/* What is a tree. */
law(( member(T, [t, t(a,1,-,t,t), t(b,1,<,t(a,1,-,t,t),t)]), is_assoc(T) ), yes, [yes,yes,yes]).
law(( member(T, [_, x, t(a,1), t(a,1,<,t,t), t(b,1,<,t(c,1,-,t,t),t), t(b,1,-,t(a,1,-,t,t),t)]),
      is_assoc(T) ), T, []).
law(get_assoc(a, _, _), yes, raises(instantiation_error)).
law(get_assoc(a, tree, _), yes, raises(type_error(btree, tree))).
law(get_assoc(a, t(a,1), _), yes, raises(type_error(btree, t(a,1)))).
law(gen_assoc(a, _, _), yes, raises(instantiation_error)).
law(gen_assoc(a, tree, _), yes, raises(type_error(btree, tree))).
/* The others are defined by rules, and no rule matches. */
no_rule(G) :- catch(( call(G), fail ), error(existence_error(matching_rule, _), _), true).
law(( member(G, [put_assoc(a,_,1,_), put_assoc(a,tree,1,_), put_assoc(a,t(b,1,<,_,t),1,_),
                 get_assoc(a,_,_,_,_), get_assoc(a,tree,_,_,_), del_assoc(a,_,_,_),
                 del_assoc(a,tree,_,_), min_assoc(_,_,_), min_assoc(tree,_,_), max_assoc(_,_,_),
                 max_assoc(tree,_,_), gen_assoc(_,_,_), gen_assoc(_,tree,_), map_assoc(small,_),
                 map_assoc(small,tree), map_assoc(succ,_,_), map_assoc(succ,_,t(a,1,-,t,t))]),
      \+ no_rule(G) ), G, []).
law(list_to_assoc(_, _), yes, raises(instantiation_error)).
law(list_to_assoc([a], _), yes, raises(type_error(pair, a))).
law(list_to_assoc([a-1,a-2], _), yes, raises(domain_error(unique_key_pairs, [a-1,a-2]))).
law(ord_list_to_assoc([a-1,a-2], _), yes, raises(domain_error(key_ordered_pairs, [a-1,a-2]))).
law(ord_list_to_assoc([b-1,a-2], _), yes, raises(domain_error(key_ordered_pairs, [b-1,a-2]))).
law(ord_list_to_assoc([a], _), yes, raises(domain_error(key_ordered_pairs, [a]))).

/* Many keys, in and out again. */
law(( findall(K, ( between(1, 5000, I), K is (I*7919) mod 5003 ), Ks), inserted(Ks, t, T),
      is_assoc(T), assoc_to_keys(T, Ls), sort(Ks, Ls), get_assoc(77, T, V), deleted(Ks, T, E) ),
    V-E, [v(77)-t]).

:- initialization(( check_laws(assoc), halt )).
