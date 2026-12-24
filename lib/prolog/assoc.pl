:- module(assoc, [empty_assoc/1, is_assoc/1, get_assoc/3, get_assoc/5, put_assoc/4, gen_assoc/3,
                  min_assoc/3, max_assoc/3, del_assoc/4, del_min_assoc/4, del_max_assoc/4,
                  assoc_to_list/2, assoc_to_keys/2, assoc_to_values/2,
                  list_to_assoc/2, ord_list_to_assoc/2, map_assoc/2, map_assoc/3]).
:- autoload(library(error)).
:- meta_predicate map_assoc(1,?), map_assoc(2,?,?).

% A persistent AVL tree: t, or t(Key,Value,Lean,Left,Right), where Lean is <, - or > as the left
% side is higher, the sides are level, or the right side is higher. An update shares the branches
% that it doesn't touch.
empty_assoc(t).

get_assoc(Key, Assoc, Value) :- tree(Assoc), look_up(Assoc, Key, Value).
look_up(t(K,V,_,L,R), Key, Value) :-
    compare(Order, Key, K),
    ( Order = (=) -> Value = V
    ; Order = (<) -> look_up(L, Key, Value)
    ; look_up(R, Key, Value) ).
tree(Assoc) :-
    ( var(Assoc) -> instantiation_error(Assoc)
    ; Assoc = t -> true
    ; Assoc = t(_,_,_,_,_) -> true
    ; type_error(btree, Assoc) ).

% The same tree with another value at Key.
get_assoc(Key, t(K,V,B,L,R), Value, t(K,W,B,X,Y), New) :-
    compare(Order, Key, K),
    ( Order = (=) -> Value = V, New = W, X = L, Y = R
    ; Order = (<) -> V = W, Y = R, get_assoc(Key, L, Value, X, New)
    ; V = W, X = L, get_assoc(Key, R, Value, Y, New) ).

put_assoc(Key, Assoc, Value, New) :- put(Assoc, Key, Value, New, _).

% Each update also tells by how much the height of the tree changed.
put(t, K, V, t(K,V,-,t,t), 1).
put(t(K0,V0,B,L,R), K, V, New, Up) :-
    compare(Order, K, K0),
    ( Order = (=) -> New = t(K,V,B,L,R), Up = 0
    ; Order = (<) -> put(L, K, V, X, D), node(D, 0, K0, V0, B, X, R, New, Up)
    ; put(R, K, V, X, D), node(0, D, K0, V0, B, L, X, New, Up) ).

% The node whose left and right sides have changed in height by DL and DR.
node(0, 0, K, V, B, L, R, t(K,V,B,L,R), 0) :- !.
node(DL, DR, K, V, B, L, R, New, Up) :-
    lean(B, N), Right is N+DR, Lean is Right-DL,
    Change is max(DL,Right)-max(0,N),
    ( lean(C, Lean) -> New = t(K,V,C,L,R), Up = Change
    ; Lean > 0 -> raise_right(R, K, V, L, New, D), Up is Change+D
    ; raise_left(L, K, V, R, New, D), Up is Change+D ).
lean(<, -1).
lean(-, 0).
lean(>, 1).

% The side that is higher by two gives the new root, itself or its inner child.
raise_right(t(P,U,B,M,R), K, V, L, New, D) :-
    ( B = (>) -> New = t(P,U,-,t(K,V,-,L,M),R), D = -1
    ; B = (-) -> New = t(P,U,<,t(K,V,>,L,M),R), D = 0
    ; M = t(Q,W,C,ML,MR), halves(C, BL, BR),
      New = t(Q,W,-,t(K,V,BL,L,ML),t(P,U,BR,MR,R)), D = -1 ).
raise_left(t(P,U,B,L,M), K, V, R, New, D) :-
    ( B = (<) -> New = t(P,U,-,L,t(K,V,-,M,R)), D = -1
    ; B = (-) -> New = t(P,U,>,L,t(K,V,<,M,R)), D = 0
    ; M = t(Q,W,C,ML,MR), halves(C, BL, BR),
      New = t(Q,W,-,t(P,U,BL,L,ML),t(K,V,BR,MR,R)), D = -1 ).
halves(<, -, >).
halves(-, -, -).
halves(>, <, -).

del_assoc(Key, Assoc, Value, New) :- del(Assoc, Key, Value, New, _).
del(t(K0,V0,B,L,R), K, V, New, Up) :-
    compare(Order, K, K0),
    ( Order = (=) -> V = V0, without_root(L, R, B, New, Up)
    ; Order = (<) -> del(L, K, V, X, D), node(D, 0, K0, V0, B, X, R, New, Up)
    ; del(R, K, V, X, D), node(0, D, K0, V0, B, L, X, New, Up) ).
without_root(t, R, _, R, -1) :- !.
without_root(L, t, _, L, -1) :- !.
without_root(L, R, B, New, Up) :-  % the higher side gives the new root
    ( B = (>) -> del_min(R, K, V, X, D), node(0, D, K, V, B, L, X, New, Up)
    ; del_max(L, K, V, X, D), node(D, 0, K, V, B, X, R, New, Up) ).

del_min_assoc(Assoc, Key, Value, New) :- del_min(Assoc, Key, Value, New, _).
del_max_assoc(Assoc, Key, Value, New) :- del_max(Assoc, Key, Value, New, _).
del_min(t(K,V,B,L,R), Key, Value, New, Up) :-
    ( L == t -> Key = K, Value = V, New = R, Up = -1
    ; del_min(L, Key, Value, X, D), node(D, 0, K, V, B, X, R, New, Up) ).
del_max(t(K,V,B,L,R), Key, Value, New, Up) :-
    ( R == t -> Key = K, Value = V, New = L, Up = -1
    ; del_max(R, Key, Value, X, D), node(0, D, K, V, B, L, X, New, Up) ).

min_assoc(t(K,V,_,L,_), Key, Value) :-
    ( L == t -> Key = K, Value = V ; min_assoc(L, Key, Value) ).
max_assoc(t(K,V,_,_,R), Key, Value) :-
    ( R == t -> Key = K, Value = V ; max_assoc(R, Key, Value) ).

gen_assoc(Key, Assoc, Value) :-
    tree(Assoc),
    ( ground(Key) -> look_up(Assoc, Key, Value) ; in_order(Assoc, Key, Value) ).
in_order(t(K,V,_,L,R), Key, Value) :-
    ( in_order(L, Key, Value) ; Key = K, Value = V ; in_order(R, Key, Value) ).

assoc_to_list(Assoc, Pairs) :- given(Assoc), pairs(Assoc, Pairs, []).
given(Assoc) :- ( var(Assoc) -> instantiation_error(Assoc) ; true ).
pairs(t, Pairs, Pairs).
pairs(t(K,V,_,L,R), Pairs, End) :- pairs(L, Pairs, [K-V|Rest]), pairs(R, Rest, End).
assoc_to_keys(Assoc, Keys) :- given(Assoc), keys(Assoc, Keys, []).
keys(t, Keys, Keys).
keys(t(K,_,_,L,R), Keys, End) :- keys(L, Keys, [K|Rest]), keys(R, Rest, End).
assoc_to_values(Assoc, Values) :- given(Assoc), values(Assoc, Values, []).
values(t, Values, Values).
values(t(_,V,_,L,R), Values, End) :- values(L, Values, [V|Rest]), values(R, Rest, End).

list_to_assoc(List, Assoc) :-
    keysort(List, Pairs),
    ( ascending(Pairs) -> level_tree(Pairs, Assoc) ; domain_error(unique_key_pairs, List) ).
ord_list_to_assoc(Pairs, Assoc) :-
    given(Pairs),
    ( is_list(Pairs), ascending(Pairs) -> level_tree(Pairs, Assoc)
    ; domain_error(key_ordered_pairs, Pairs) ).
ascending([]).
ascending([P|Pairs]) :- nonvar(P), P = K-_, ascending(Pairs, K).
ascending([], _).
ascending([P|Pairs], J) :- nonvar(P), P = K-_, J @< K, ascending(Pairs, K).

% The left side gets the odd one, so it is higher only where the size is a power of two.
level_tree(Pairs, Tree) :- length(Pairs, N), level_tree(N, Pairs, [], Tree).
level_tree(0, Pairs, Pairs, t) :- !.
level_tree(N, Pairs, End, t(K,V,B,L,R)) :-
    I is N//2, J is N-1-I,
    ( N > 1, N /\ (N-1) =:= 0 -> B = (<) ; B = (-) ),
    level_tree(I, Pairs, [K-V|Rest], L), level_tree(J, Rest, End, R).

map_assoc(_, t).
map_assoc(P, t(_,V,_,L,R)) :- map_assoc(P, L), call(P, V), map_assoc(P, R).
map_assoc(_, t, t).
map_assoc(P, t(K,V,B,L,R), t(K,W,B,X,Y)) :- map_assoc(P, L, X), call(P, V, W), map_assoc(P, R, Y).

% A tree with its keys in order and every node as level as it says.
is_assoc(Assoc) :- nonvar(Assoc), height(Assoc, _), keys(Assoc, Keys, []), sort(Keys, Sorted), Keys == Sorted.
height(Tree, H) :- Tree == t, !, H = 0.
height(Tree, H) :-
    nonvar(Tree), Tree = t(_,_,B,L,R), nonvar(B), lean(B, N),
    height(L, HL), height(R, HR), N =:= HR-HL, H is max(HL,HR)+1.
