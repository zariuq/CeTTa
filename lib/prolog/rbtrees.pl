:- module(rbtrees, [
    rb_new/1, rb_empty/1, list_to_rbtree/2, ord_list_to_rbtree/2, is_rbtree/1,
    rb_lookup/3, rb_in/3, rb_min/3, rb_max/3, rb_next/4, rb_previous/4,
    rb_insert/4, rb_insert_new/4, rb_update/4, rb_update/5, rb_apply/4,
    rb_delete/3, rb_delete/4, rb_del_min/4, rb_del_max/4,
    rb_visit/2, rb_visit_range/4, rb_keys/2, rb_size/2, rb_clone/3,
    rb_map/2, rb_map/3, rb_partial_map/4, rb_fold/4
]).
:- autoload(library(error)).
:- autoload(library(lists)).

:- meta_predicate(rb_apply(+, +, 2, -)).
:- meta_predicate(rb_map(?, 1)).
:- meta_predicate(rb_map(+, 2, -)).
:- meta_predicate(rb_partial_map(+, +, 2, -)).
:- meta_predicate(rb_fold(3, +, +, -)).

/* Red-black trees ordered by the standard order of their keys. A tree is
 * t(Node), and a node is e, red(Left, Key, Value, Right) or
 * black(Left, Key, Value, Right). No red node has a red child, and every
 * path to an e passes the same number of black nodes. */

:- det((rb_new/1, ord_list_to_rbtree/2, rb_insert/4, rb_visit/2, rb_visit_range/4, rb_keys/2, rb_size/2,
        rb_clone/3)).
rb_new(t(e)).
rb_empty(t(e)).

root(Tree, Goal, Node) :-
    ( nonvar(Tree), Tree = t(Found) -> Node = Found
    ; functor(Goal, Name, Arity),
      throw(error(existence_error(matching_rule, rbtrees:Goal), context(rbtrees:Name/Arity, _))) ).

/* A list becomes a tree whose levels are full, except the last, which is red. */
list_to_rbtree(List, Tree) :- sort(List, Sorted), ord_list_to_rbtree(Sorted, Tree).
ord_list_to_rbtree(List, t(Node)) :-
    must_be(list, List),
    length(List, Size),
    Full is msb(Size+1),
    build(Size, Full, List, [], Node).

build(0, _, List, List, e) :- !.
build(Size, Level, List, Rest, Node) :-
    Before is (Size-1)//2, After is Size-1-Before, Next is Level-1,
    build(Before, Next, List, [Pair|List1], Left),
    ( Pair = Key-Value -> true ; type_error(pair, Pair) ),
    build(After, Next, List1, Rest, Right),
    ( Level =:= 0 -> Node = red(Left, Key, Value, Right) ; Node = black(Left, Key, Value, Right) ).

is_rbtree(Tree) :-
    nonvar(Tree), Tree = t(Node),
    valid(Node, black, _),
    keys(Node, Keys, []),
    ascending(Keys).

valid(Node, _, _) :- var(Node), !, fail.
valid(e, _, 0).
valid(red(Left, _, _, Right), black, Height) :- valid(Left, red, Height), valid(Right, red, Height).
valid(black(Left, _, _, Right), _, Height) :-
    valid(Left, black, Below), valid(Right, black, Below), Height is Below+1.

ascending([]).
ascending([Key|Keys]) :- ascending(Keys, Key).
ascending([], _).
ascending([Key|Keys], Last) :- Last @< Key, ascending(Keys, Key).

/* Search. */
rb_lookup(Key, Value, Tree) :-
    root(Tree, rb_lookup(Key, Value, Tree), Node), lookup(Node, Key, Found), Value = Found.

lookup(red(Left, K, V, Right), Key, Value) :- compare(Order, Key, K), lookup(Order, Left, V, Right, Key, Value).
lookup(black(Left, K, V, Right), Key, Value) :- compare(Order, Key, K), lookup(Order, Left, V, Right, Key, Value).
lookup(=, _, Value, _, _, Value).
lookup(<, Left, _, _, Key, Value) :- lookup(Left, Key, Value).
lookup(>, _, _, Right, Key, Value) :- lookup(Right, Key, Value).

rb_in(Key, Value, Tree) :-
    root(Tree, rb_in(Key, Value, Tree), Node),
    ( ground(Key) -> lookup(Node, Key, Found), Value = Found ; in(Node, Key, Value) ).

in(Node, Key, Value) :- parts(Node, Left, _, _, _), in(Left, Key, Value).
in(Node, Key, Value) :- parts(Node, _, Key, Value, _).
in(Node, Key, Value) :- parts(Node, _, _, _, Right), in(Right, Key, Value).

parts(red(Left, Key, Value, Right), Left, Key, Value, Right).
parts(black(Left, Key, Value, Right), Left, Key, Value, Right).

rb_min(Tree, Key, Value) :-
    root(Tree, rb_min(Tree, Key, Value), Node), min(Node, K, V), Key = K, Value = V.
rb_max(Tree, Key, Value) :-
    root(Tree, rb_max(Tree, Key, Value), Node), max(Node, K, V), Key = K, Value = V.

min(Node, Key, Value) :- parts(Node, Left, K, V, _), ( Left == e -> Key = K, Value = V ; min(Left, Key, Value) ).
max(Node, Key, Value) :- parts(Node, _, K, V, Right), ( Right == e -> Key = K, Value = V ; max(Right, Key, Value) ).

/* The neighbours of a key of the tree: in the subtree beside it, or else the
 * last key that was passed on the other side. */
rb_next(Tree, Key, Next, Value) :-
    root(Tree, rb_next(Tree, Key, Next, Value), Node), next(Node, Key, none, K-V), Next = K, Value = V.
rb_previous(Tree, Key, Previous, Value) :-
    root(Tree, rb_previous(Tree, Key, Previous, Value), Node), previous(Node, Key, none, K-V),
    Previous = K, Value = V.

next(Node, Key, Passed, Next) :-
    parts(Node, Left, K, V, Right),
    compare(Order, Key, K),
    ( Order = (<) -> next(Left, Key, K-V, Next)
    ; Order = (>) -> next(Right, Key, Passed, Next)
    ; Right == e -> Next = Passed
    ; min(Right, NextKey, NextValue), Next = NextKey-NextValue ).
previous(Node, Key, Passed, Previous) :-
    parts(Node, Left, K, V, Right),
    compare(Order, Key, K),
    ( Order = (<) -> previous(Left, Key, Passed, Previous)
    ; Order = (>) -> previous(Right, Key, K-V, Previous)
    ; Left == e -> Previous = Passed
    ; max(Left, PreviousKey, PreviousValue), Previous = PreviousKey-PreviousValue ).

/* Insertion adds a red node and repairs a red child of a red node on the
 * way back (Okasaki 1999). */
rb_insert(Tree, Key, Value, NewTree) :-
    root(Tree, rb_insert(Tree, Key, Value, NewTree), Node),
    insert(Node, Key, Value, any, New), black_root(New, NewTree).
rb_insert_new(Tree, Key, Value, NewTree) :-
    root(Tree, rb_insert_new(Tree, Key, Value, NewTree), Node),
    insert(Node, Key, Value, new, New), black_root(New, NewTree).

black_root(Node, Tree) :- blacken(Node, Black), Tree = t(Black).
blacken(e, e).
blacken(red(A, K, V, B), black(A, K, V, B)).
blacken(black(A, K, V, B), black(A, K, V, B)).

insert(e, Key, Value, _, red(e, Key, Value, e)).
insert(red(Left, K, V, Right), Key, Value, Which, Node) :-
    compare(Order, Key, K), insert_red(Order, Left, K, V, Right, Key, Value, Which, Node).
insert(black(Left, K, V, Right), Key, Value, Which, Node) :-
    compare(Order, Key, K), insert_black(Order, Left, K, V, Right, Key, Value, Which, Node).

insert_red(=, Left, Key, _, Right, _, Value, any, red(Left, Key, Value, Right)).
insert_red(<, Left, K, V, Right, Key, Value, Which, red(New, K, V, Right)) :- insert(Left, Key, Value, Which, New).
insert_red(>, Left, K, V, Right, Key, Value, Which, red(Left, K, V, New)) :- insert(Right, Key, Value, Which, New).

insert_black(=, Left, Key, _, Right, _, Value, any, black(Left, Key, Value, Right)).
insert_black(<, Left, K, V, Right, Key, Value, Which, Node) :-
    insert(Left, Key, Value, Which, New), left_grown(New, K, V, Right, Node).
insert_black(>, Left, K, V, Right, Key, Value, Which, Node) :-
    insert(Right, Key, Value, Which, New), right_grown(New, Left, K, V, Node).

/* A black node whose left or right part may be a red node with a red child. */
left_grown(red(red(A, Kx, Vx, B), Ky, Vy, C), Kz, Vz, D, Node) :- !,
    Node = red(black(A, Kx, Vx, B), Ky, Vy, black(C, Kz, Vz, D)).
left_grown(red(A, Kx, Vx, red(B, Ky, Vy, C)), Kz, Vz, D, Node) :- !,
    Node = red(black(A, Kx, Vx, B), Ky, Vy, black(C, Kz, Vz, D)).
left_grown(Left, K, V, Right, black(Left, K, V, Right)).
right_grown(red(red(B, Ky, Vy, C), Kz, Vz, D), A, Kx, Vx, Node) :- !,
    Node = red(black(A, Kx, Vx, B), Ky, Vy, black(C, Kz, Vz, D)).
right_grown(red(B, Ky, Vy, red(C, Kz, Vz, D)), A, Kx, Vx, Node) :- !,
    Node = red(black(A, Kx, Vx, B), Ky, Vy, black(C, Kz, Vz, D)).
right_grown(Right, Left, K, V, black(Left, K, V, Right)).

/* A change of one value keeps the shape. */
rb_update(Tree, Key, Value, NewTree) :-
    root(Tree, rb_update(Tree, Key, Value, NewTree), Node), change(Node, Key, _, Value, New), NewTree = t(New).
rb_update(Tree, Key, Before, Value, NewTree) :-
    root(Tree, rb_update(Tree, Key, Before, Value, NewTree), Node),
    change(Node, Key, Old, Value, New), Before = Old, NewTree = t(New).
rb_apply(Tree, Key, Goal, NewTree) :-
    root(Tree, rb_apply(Tree, Key, Goal, NewTree), Node),
    change(Node, Key, Old, Value, New), call(Goal, Old, Value), !, NewTree = t(New).

change(red(Left, K, V, Right), Key, Old, Value, Node) :-
    compare(Order, Key, K), change(Order, Left, V, Right, Key, Old, Value, Left1, V1, Right1),
    Node = red(Left1, K, V1, Right1).
change(black(Left, K, V, Right), Key, Old, Value, Node) :-
    compare(Order, Key, K), change(Order, Left, V, Right, Key, Old, Value, Left1, V1, Right1),
    Node = black(Left1, K, V1, Right1).
change(=, Left, Old, Right, _, Old, Value, Left, Value, Right).
change(<, Left, V, Right, Key, Old, Value, New, V, Right) :- change(Left, Key, Old, Value, New).
change(>, Left, V, Right, Key, Old, Value, Left, V, New) :- change(Right, Key, Old, Value, New).

/* Deletion joins the two parts of the deleted node. A part that has lost a
 * black node on its paths is repaired by its sibling (Kahrs 2001). */
rb_delete(Tree, Key, NewTree) :-
    root(Tree, rb_delete(Tree, Key, NewTree), Node), delete(Node, Key, _, New), black_root(New, NewTree).
rb_delete(Tree, Key, Value, NewTree) :-
    root(Tree, rb_delete(Tree, Key, Value, NewTree), Node),
    delete(Node, Key, Old, New), Value = Old, black_root(New, NewTree).
rb_del_min(Tree, Key, Value, NewTree) :-
    root(Tree, rb_del_min(Tree, Key, Value, NewTree), Node),
    min(Node, K, V), delete(Node, K, _, New), Key = K, Value = V, black_root(New, NewTree).
rb_del_max(Tree, Key, Value, NewTree) :-
    root(Tree, rb_del_max(Tree, Key, Value, NewTree), Node),
    max(Node, K, V), delete(Node, K, _, New), Key = K, Value = V, black_root(New, NewTree).

delete(Node, Key, Value, New) :-
    parts(Node, Left, K, V, Right),
    compare(Order, Key, K),
    delete(Order, Left, K, V, Right, Key, Value, New).

delete(=, Left, _, Value, Right, _, Value, New) :- join(Left, Right, New).
delete(<, Left, K, V, Right, Key, Value, New) :-
    delete(Left, Key, Value, Part),
    ( Left = black(_, _, _, _) -> left_lost(Part, K, V, Right, New) ; New = red(Part, K, V, Right) ).
delete(>, Left, K, V, Right, Key, Value, New) :-
    delete(Right, Key, Value, Part),
    ( Right = black(_, _, _, _) -> right_lost(Part, Left, K, V, New) ; New = red(Left, K, V, Part) ).

left_lost(red(A, Kx, Vx, B), K, V, Right, New) :- !, New = red(black(A, Kx, Vx, B), K, V, Right).
left_lost(Left, K, V, black(A, Ky, Vy, B), New) :- !, balance(Left, K, V, red(A, Ky, Vy, B), New).
left_lost(Left, K, V, red(black(A, Ky, Vy, B), Kz, Vz, C), red(black(Left, K, V, A), Ky, Vy, Rest)) :-
    redden(C, D), balance(B, Kz, Vz, D, Rest).

right_lost(red(A, Kx, Vx, B), Left, K, V, New) :- !, New = red(Left, K, V, black(A, Kx, Vx, B)).
right_lost(Right, black(A, Kx, Vx, B), K, V, New) :- !, balance(red(A, Kx, Vx, B), K, V, Right, New).
right_lost(Right, red(A, Kx, Vx, black(B, Ky, Vy, C)), K, V, red(Rest, Ky, Vy, black(C, K, V, Right))) :-
    redden(A, D), balance(D, Kx, Vx, B, Rest).

redden(black(A, K, V, B), red(A, K, V, B)).

balance(red(A, Kx, Vx, B), K, V, red(C, Ky, Vy, D), New) :- !,
    New = red(black(A, Kx, Vx, B), K, V, black(C, Ky, Vy, D)).
balance(Left, K, V, Right, New) :-
    ( Left = red(_, _, _, _) -> left_grown(Left, K, V, Right, New) ; right_grown(Right, Left, K, V, New) ).

/* Join two trees of the same black height, all keys of the first before
 * those of the second. */
join(e, Right, New) :- !, New = Right.
join(Left, e, New) :- !, New = Left.
join(red(A, Kx, Vx, B), red(C, Ky, Vy, D), New) :- !,
    join(B, C, Middle),
    ( Middle = red(B1, K, V, C1) -> New = red(red(A, Kx, Vx, B1), K, V, red(C1, Ky, Vy, D))
    ; New = red(A, Kx, Vx, red(Middle, Ky, Vy, D)) ).
join(black(A, Kx, Vx, B), black(C, Ky, Vy, D), New) :- !,
    join(B, C, Middle),
    ( Middle = red(B1, K, V, C1) -> New = red(black(A, Kx, Vx, B1), K, V, black(C1, Ky, Vy, D))
    ; left_lost(A, Kx, Vx, black(Middle, Ky, Vy, D), New) ).
join(Left, red(B, K, V, C), New) :- !, join(Left, B, Part), New = red(Part, K, V, C).
join(red(A, K, V, B), Right, red(A, K, V, Part)) :- join(B, Right, Part).

/* The whole tree in the order of its keys. */
rb_visit(Tree, Pairs) :- root(Tree, rb_visit(Tree, Pairs), Node), pairs(Node, List, []), Pairs = List.
rb_keys(Tree, Keys) :- root(Tree, rb_keys(Tree, Keys), Node), keys(Node, List, []), Keys = List.
rb_size(Tree, Size) :- root(Tree, rb_size(Tree, Size), Node), size(Node, 0, Count), Size = Count.

pairs(e, Rest, Rest).
pairs(red(Left, Key, Value, Right), Pairs, Rest) :- pairs(Left, Pairs, [Key-Value|More]), pairs(Right, More, Rest).
pairs(black(Left, Key, Value, Right), Pairs, Rest) :- pairs(Left, Pairs, [Key-Value|More]), pairs(Right, More, Rest).

% The pairs with Min @=< Key @=< Max. Whatever lies outside is not looked at.
rb_visit_range(Tree, Min, Max, Pairs) :-
    root(Tree, rb_visit_range(Tree, Min, Max, Pairs), Node),
    range(Node, Min, Max, List, []), Pairs = List.
range(e, _, _, Rest, Rest).
range(red(Left, Key, Value, Right), Min, Max, Pairs, Rest) :-
    range(Left, Key, Value, Right, Min, Max, Pairs, Rest).
range(black(Left, Key, Value, Right), Min, Max, Pairs, Rest) :-
    range(Left, Key, Value, Right, Min, Max, Pairs, Rest).
range(Left, Key, Value, Right, Min, Max, Pairs, Rest) :-
    (   Key @< Min -> range(Right, Min, Max, Pairs, Rest)
    ;   Key @> Max -> range(Left, Min, Max, Pairs, Rest)
    ;   range(Left, Min, Max, Pairs, [Key-Value|More]),
        range(Right, Min, Max, More, Rest)
    ).

keys(e, Rest, Rest).
keys(red(Left, Key, _, Right), Keys, Rest) :- keys(Left, Keys, [Key|More]), keys(Right, More, Rest).
keys(black(Left, Key, _, Right), Keys, Rest) :- keys(Left, Keys, [Key|More]), keys(Right, More, Rest).

size(e, N, N).
size(red(Left, _, _, Right), N0, N) :- size(Left, N0, N1), N2 is N1+1, size(Right, N2, N).
size(black(Left, _, _, Right), N0, N) :- size(Left, N0, N1), N2 is N1+1, size(Right, N2, N).

/* The same keys with new variables as their values. */
rb_clone(Tree, NewTree, Pairs) :-
    root(Tree, rb_clone(Tree, NewTree, Pairs), Node), clone(Node, New, List, []), NewTree = t(New), Pairs = List.
clone(e, e, Rest, Rest).
clone(red(Left, Key, _, Right), red(Left1, Key, Value, Right1), Pairs, Rest) :-
    clone(Left, Left1, Pairs, [Key-Value|More]), clone(Right, Right1, More, Rest).
clone(black(Left, Key, _, Right), black(Left1, Key, Value, Right1), Pairs, Rest) :-
    clone(Left, Left1, Pairs, [Key-Value|More]), clone(Right, Right1, More, Rest).

rb_map(Tree, Goal) :- root(Tree, rb_map(Tree, Goal), Node), holds(Node, Goal).
holds(e, _).
holds(red(Left, _, Value, Right), Goal) :- holds(Left, Goal), call(Goal, Value), holds(Right, Goal).
holds(black(Left, _, Value, Right), Goal) :- holds(Left, Goal), call(Goal, Value), holds(Right, Goal).

rb_map(Tree, Goal, NewTree) :- root(Tree, rb_map(Tree, Goal, NewTree), Node), map(Node, Goal, New), NewTree = t(New).
map(e, _, e).
map(red(Left, Key, Value, Right), Goal, red(Left1, Key, Value1, Right1)) :-
    map(Left, Goal, Left1), call(Goal, Value, Value1), map(Right, Goal, Right1).
map(black(Left, Key, Value, Right), Goal, black(Left1, Key, Value1, Right1)) :-
    map(Left, Goal, Left1), call(Goal, Value, Value1), map(Right, Goal, Right1).

rb_fold(Goal, Tree, State0, State) :-
    root(Tree, rb_fold(Goal, Tree, State0, State), Node), fold(Node, Goal, State0, State).
fold(e, _, State, State).
fold(red(Left, Key, Value, Right), Goal, S0, S) :-
    fold(Left, Goal, S0, S1), call(Goal, Key-Value, S1, S2), fold(Right, Goal, S2, S).
fold(black(Left, Key, Value, Right), Goal, S0, S) :-
    fold(Left, Goal, S0, S1), call(Goal, Key-Value, S1, S2), fold(Right, Goal, S2, S).

/* Apply Goal to the values of some keys, given in ascending order. */
rb_partial_map(Tree, Keys, Goal, NewTree) :-
    root(Tree, rb_partial_map(Tree, Keys, Goal, NewTree), Node),
    partial_map(Node, Keys, Left, Goal, New), Left == [], NewTree = t(New).

partial_map(Node, [], [], _, Node) :- !.
partial_map(e, Keys, Keys, _, e).
partial_map(red(Left, K, V, Right), Keys, Rest, Goal, red(Left1, K, V1, Right1)) :-
    partial_map(Left, K, V, Right, Keys, Rest, Goal, Left1, V1, Right1).
partial_map(black(Left, K, V, Right), Keys, Rest, Goal, black(Left1, K, V1, Right1)) :-
    partial_map(Left, K, V, Right, Keys, Rest, Goal, Left1, V1, Right1).

partial_map(Left, K, V, Right, [Key|Keys], Rest, Goal, Left1, V1, Right1) :-
    ( Key @< K -> partial_map(Left, [Key|Keys], Keys1, Goal, Left1) ; Left1 = Left, Keys1 = [Key|Keys] ),
    ( Keys1 = [Next|Keys2], Next == K -> call(Goal, V, V1)
    ; V1 = V, Keys2 = Keys1, \+ ( Keys1 = [Next|_], Next @< K ) ),
    partial_map(Right, Keys2, Rest, Goal, Right1).
