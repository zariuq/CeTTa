:- module(assoc, [empty_assoc/1, is_assoc/1, get_assoc/3, get_assoc/5, put_assoc/4, gen_assoc/3,
                  min_assoc/3, max_assoc/3, del_assoc/4, del_min_assoc/4, del_max_assoc/4,
                  assoc_to_list/2, assoc_to_keys/2, assoc_to_values/2,
                  list_to_assoc/2, ord_list_to_assoc/2, map_assoc/2, map_assoc/3]).
:- autoload(library(error)).
:- meta_predicate map_assoc(1,?), map_assoc(2,?,?).

% A persistent AVL tree: t, or t(Key,Value,Lean,Left,Right), where Lean is <, - or > as the left
% side is higher, the sides are level, or the right side is higher. An update shares the branches
% that it doesn't touch. An unknown tree is an error: no rule matches it. The error names the
% predicate that the program calls, not the one that walks through the tree.
no_rule(Goal) :- existence_error(matching_rule, assoc:Goal).
empty_assoc(t).

get_assoc(Key, Assoc, Value) :- tree(Assoc), look_up(Assoc, Key, Value).
look_up(t(K,V,_,L,R), Key, Value) :-
    ( Key @< K -> nonvar(L), look_up(L, Key, Value)
    ; Key == K -> Value = V
    ; nonvar(R), look_up(R, Key, Value) ).
tree(Assoc) :- var(Assoc), !, instantiation_error(Assoc).
tree(t(_,_,_,_,_)) :- !.
tree(t) :- !.
tree(Assoc) :- type_error(btree, Assoc).

% The same tree with another value at Key.
get_assoc(Key, t(K,V,B,L,R), Value, Changed, New) =>
    ( Key @< K -> Changed = t(K,V,B,X,R), get_assoc(Key, L, Value, X, New)
    ; Key == K -> Value = V, Changed = t(K,New,B,L,R)
    ; Changed = t(K,V,B,L,X), get_assoc(Key, R, Value, X, New) ).
get_assoc(_, t, _, _, _) => fail.

% Each update also tells whether the tree is higher or lower than before.
put_assoc(Key, Assoc, Value, New) :- put(Assoc, Key, Value, New, _).
put(t(K0,V0,B,L,R), K, V, New, Higher) =>
    ( K @< K0 -> put(L, K, V, X, H), left_grown(H, B, K0, V0, X, R, New, Higher)
    ; K == K0 -> New = t(K,V,B,L,R), Higher = no
    ; put(R, K, V, X, H), right_grown(H, B, K0, V0, L, X, New, Higher) ).
put(t, K, V, New, Higher) => New = t(K,V,-,t,t), Higher = yes.
put(Assoc, K, V, New, _) => no_rule(put_assoc(K, Assoc, V, New)).

left_grown(no, B, K, V, L, R, t(K,V,B,L,R), no).
left_grown(yes, B, K, V, L, R, New, Higher) :- left_higher(B, K, V, L, R, New, Higher).
left_higher(-, K, V, L, R, t(K,V,<,L,R), yes).
left_higher(>, K, V, L, R, t(K,V,-,L,R), no).
left_higher(<, K, V, t(P,U,B,L,M), R, New, no) :- raise_left(B, P, U, L, M, K, V, R, New, yes).
right_grown(no, B, K, V, L, R, t(K,V,B,L,R), no).
right_grown(yes, B, K, V, L, R, New, Higher) :- right_higher(B, K, V, L, R, New, Higher).
right_higher(-, K, V, L, R, t(K,V,>,L,R), yes).
right_higher(<, K, V, L, R, t(K,V,-,L,R), no).
right_higher(>, K, V, L, t(P,U,B,M,R), New, no) :- raise_right(B, P, U, M, R, K, V, L, New, yes).

% Of a side that is higher by two the new root is its own root P, or the root Q of its inner part.
% The last argument tells whether that makes the tree lower.
raise_left(<, P, U, L, M, K, V, R, t(P,U,-,L,t(K,V,-,M,R)), yes).
raise_left(-, P, U, L, M, K, V, R, t(P,U,>,L,t(K,V,<,M,R)), no).
raise_left(>, P, U, L, t(Q,W,C,ML,MR), K, V, R, t(Q,W,-,t(P,U,BL,L,ML),t(K,V,BR,MR,R)), yes) :-
    halves(C, BL, BR).
raise_right(>, P, U, M, R, K, V, L, t(P,U,-,t(K,V,-,L,M),R), yes).
raise_right(-, P, U, M, R, K, V, L, t(P,U,<,t(K,V,>,L,M),R), no).
raise_right(<, P, U, t(Q,W,C,ML,MR), R, K, V, L, t(Q,W,-,t(K,V,BL,L,ML),t(P,U,BR,MR,R)), yes) :-
    halves(C, BL, BR).
halves(<, -, >).
halves(-, -, -).
halves(>, <, -).

del_assoc(Key, Assoc, Value, New) :- del(Assoc, Key, Value, New, _).
del(t(K0,V0,B,L,R), K, V, New, Lower) =>
    ( K @< K0 -> del(L, K, V, X, S), left_shrunk(S, B, K0, V0, X, R, New, Lower)
    ; K == K0 -> V = V0, without_root(L, R, B, New, Lower)
    ; del(R, K, V, X, S), right_shrunk(S, B, K0, V0, L, X, New, Lower) ).
del(t, _, _, _, _) => fail.
del(Assoc, K, V, New, _) => no_rule(del_assoc(K, Assoc, V, New)).
without_root(t, R, _, New, Lower) => New = R, Lower = yes.
without_root(L, t, _, New, Lower) => New = L, Lower = yes.
without_root(L, R, B, New, Lower) =>  % the higher side gives the new root
    ( B == (>) -> del_min(R, K, V, X, S), right_shrunk(S, B, K, V, L, X, New, Lower)
    ; del_max(L, K, V, X, S), left_shrunk(S, B, K, V, X, R, New, Lower) ).

left_shrunk(no, B, K, V, L, R, t(K,V,B,L,R), no).
left_shrunk(yes, B, K, V, L, R, New, Lower) :- left_lower(B, K, V, L, R, New, Lower).
left_lower(-, K, V, L, R, t(K,V,>,L,R), no).
left_lower(<, K, V, L, R, t(K,V,-,L,R), yes).
left_lower(>, K, V, L, t(P,U,B,M,R), New, Lower) :- raise_right(B, P, U, M, R, K, V, L, New, Lower).
right_shrunk(no, B, K, V, L, R, t(K,V,B,L,R), no).
right_shrunk(yes, B, K, V, L, R, New, Lower) :- right_lower(B, K, V, L, R, New, Lower).
right_lower(-, K, V, L, R, t(K,V,<,L,R), no).
right_lower(>, K, V, L, R, t(K,V,-,L,R), yes).
right_lower(<, K, V, t(P,U,B,L,M), R, New, Lower) :- raise_left(B, P, U, L, M, K, V, R, New, Lower).

del_min_assoc(Assoc, Key, Value, New) :- del_min(Assoc, Key, Value, New, _).
del_max_assoc(Assoc, Key, Value, New) :- del_max(Assoc, Key, Value, New, _).
del_min(t(K,V,B,L,R), Key, Value, New, Lower) :-
    ( L = t -> Key = K, Value = V, New = R, Lower = yes
    ; del_min(L, Key, Value, X, S), left_shrunk(S, B, K, V, X, R, New, Lower) ).
del_max(t(K,V,B,L,R), Key, Value, New, Lower) :-
    ( R = t -> Key = K, Value = V, New = L, Lower = yes
    ; del_max(R, Key, Value, X, S), right_shrunk(S, B, K, V, L, X, New, Lower) ).

min_assoc(t(K,V,_,L,_), Key, Value) => ( L == t -> Key = K, Value = V ; min_assoc(L, Key, Value) ).
min_assoc(t, _, _) => fail.
max_assoc(t(K,V,_,_,R), Key, Value) => ( R == t -> Key = K, Value = V ; max_assoc(R, Key, Value) ).
max_assoc(t, _, _) => fail.

gen_assoc(Key, Assoc, Value) :-
    ( ground(Key) -> get_assoc(Key, Assoc, Value) ; in_order(Assoc, Key, Value) ).
in_order(t(K,V,_,L,R), Key, Value) =>
    ( in_order(L, Key, Value) ; Key = K, Value = V ; in_order(R, Key, Value) ).
in_order(t, _, _) => fail.
in_order(Assoc, Key, Value) => no_rule(gen_assoc(Key, Assoc, Value)).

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
    ( ascending(Pairs) -> level_tree(Pairs, Assoc) ; domain_error(key_ordered_pairs, Pairs) ).
% The first solution for a list with an unbound end is the list that stops there.
ascending([K-_|Pairs]) :- ascending(Pairs, K).
ascending([]).
ascending([], _).
ascending([K-_|Pairs], J) :- J @< K, ascending(Pairs, K).

% The left side gets the odd one, so it is higher only where the size is a power of two.
level_tree(Pairs, Tree) :- length(Pairs, N), level_tree(N, Pairs, [], Tree).
level_tree(0, Pairs, Pairs, t) :- !.
level_tree(N, Pairs, End, t(K,V,B,L,R)) :-
    I is N//2, J is N-1-I,
    ( N > 1, N /\ (N-1) =:= 0 -> B = (<) ; B = (-) ),
    level_tree(I, Pairs, [K-V|Rest], L), level_tree(J, Rest, End, R).

map_assoc(P, Assoc) :- each(Assoc, P).
each(t(_,V,_,L,R), P) => each(L, P), call(P, V), each(R, P).
each(t, _) => true.
each(Assoc, P) => no_rule(map_assoc(P, Assoc)).
map_assoc(P, Assoc, New) :- each(Assoc, P, New).
each(t(K,V,B,L,R), P, New) => New = t(K,W,B,X,Y), each(L, P, X), call(P, V, W), each(R, P, Y).
each(t, _, New) => New = t.
each(Assoc, P, New) => no_rule(map_assoc(P, Assoc, New)).

% A tree with its keys in order and every node as level as it says.
is_assoc(Assoc) :- nonvar(Assoc), height(Assoc, _), keys(Assoc, Keys, []), sort(Keys, Sorted), Keys == Sorted.
height(Tree, H) :- Tree == t, !, H = 0.
height(Tree, H) :-
    nonvar(Tree), Tree = t(_,_,B,L,R), nonvar(B), lean(B, N),
    height(L, HL), height(R, HR), N =:= HR-HL, H is max(HL,HR)+1.
lean(<, -1).
lean(-, 0).
lean(>, 1).
