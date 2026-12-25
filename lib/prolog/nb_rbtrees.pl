:- module(nb_rbtrees, [nb_rb_insert/3, nb_rb_get_node/3, nb_rb_node_value/2, nb_rb_set_node_value/2]).

/* The trees of library(rbtrees), changed in place. A change stays when the
 * program backtracks, and every term that shares the tree sees it. A node is a
 * part of its tree until the next insertion. */

nb_rb_get_node(Tree, Key, Node) :- root(Tree, Root), find(Root, Key, Node).

root(Tree, Root) :- ( var(Tree) -> throw(error(instantiation_error, _)) ; Tree = t(Root) ).

find(Node0, Key, Node) :-
    parts(Node0, Left, Key0, Right),
    compare(Order, Key, Key0),
    find(Order, Node0, Left, Right, Key, Node).
find(=, Node, _, _, _, Node).
find(<, _, Left, _, Key, Node) :- find(Left, Key, Node).
find(>, _, _, Right, Key, Node) :- find(Right, Key, Node).

parts(red(Left, Key, _, Right), Left, Key, Right).
parts(black(Left, Key, _, Right), Left, Key, Right).

nb_rb_node_value(Node, Value) :- arg(3, Node, Value).
nb_rb_set_node_value(Node, Value) :-
    (   var(Node) -> throw(error(instantiation_error, _))
    ;   ( Node = red(_,_,_,_) ; Node = black(_,_,_,_) ) -> duplicate_term(Value, Copy), put(Node, 3, Copy)
    ;   compound(Node) -> throw(error(type_error(rbtree_node, Node), _))
    ;   throw(error(type_error(compound, Node), _))
    ).

/* The new entry comes after those with the same key. Places are the places of
 * the nodes from where it goes up to the root, as Argument-Term. What changes
 * is built anew, which are few nodes on average, and put into the tree at one
 * place. */
nb_rb_insert(Tree, Key0, Value0) :-
    root(Tree, Root),
    duplicate_term(Key0-Value0, Key-Value),
    places(Root, Key, [1-Tree], Places),
    repaired(Places, red(e,Key,Value,e), Argument, Term, Node),
    put(Term, Argument, Node).

/* The shape of a term that changes is told, because where it isn't known, all
 * terms of a program are kept in the way that lets them change. */
put(Term, Argument, Node) :-
    (   Term = red(_,_,_,_) -> nb_linkarg(Argument, Term, Node)
    ;   Term = black(_,_,_,_) -> nb_linkarg(Argument, Term, Node)
    ;   Term = t(_), nb_linkarg(Argument, Term, Node)
    ).

places(Node, Key, Places0, Places) :-
    (   parts(Node, Left, Key0, Right)
    ->  (   Key @< Key0 -> places(Left, Key, [1-Node|Places0], Places)
        ;   places(Right, Key, [4-Node|Places0], Places)
        )
    ;   Places = Places0
    ).

/* A red node may not have a red child. Such a parent has a black parent with
 * another child. If that one is red, both become black, and their parent red.
 * Else the three nodes become a black one with two red children. The root is
 * black. */
repaired([I-Term|Places], Node0, Argument, Above, Node) :-
    (   Term = red(Left, K, V, Right)
    ->  Places = [J-Grand|Places1],
        below(I, J, Node0, Left, K, V, Right, Grand, Node1, Done),
        (   Done == true -> Places1 = [Argument-Above|_], Node = Node1
        ;   repaired(Places1, Node1, Argument, Above, Node)
        )
    ;   Argument = I, Above = Term,
        (   Term = t(_), Node0 = red(A, K, V, B) -> Node = black(A, K, V, B) ; Node = Node0   )
    ).

below(I, 1, New, L, K, V, R, black(_, GK, GV, Other), Node, Done) :-
    (   Other = red(OL, OK, OV, OR)
    ->  child(I, New, L, K, V, R, Parent),
        Node = red(Parent, GK, GV, black(OL, OK, OV, OR)), Done = false
    ;   I =:= 1
    ->  Node = black(New, K, V, red(R, GK, GV, Other)), Done = true
    ;   New = red(A, NK, NV, B),
        Node = black(red(L, K, V, A), NK, NV, red(B, GK, GV, Other)), Done = true
    ).
below(I, 4, New, L, K, V, R, black(Other, GK, GV, _), Node, Done) :-
    (   Other = red(OL, OK, OV, OR)
    ->  child(I, New, L, K, V, R, Parent),
        Node = red(black(OL, OK, OV, OR), GK, GV, Parent), Done = false
    ;   I =:= 4
    ->  Node = black(red(Other, GK, GV, L), K, V, New), Done = true
    ;   New = red(A, NK, NV, B),
        Node = black(red(Other, GK, GV, A), NK, NV, red(B, K, V, R)), Done = true
    ).

child(1, New, _, K, V, R, black(New, K, V, R)).
child(4, New, L, K, V, _, black(L, K, V, New)).
