:- module(heaps, [
    empty_heap/1, singleton_heap/3, add_to_heap/4, get_from_heap/4, delete_from_heap/4,
    merge_heaps/3, min_of_heap/3, min_of_heap/5, heap_size/2, heap_to_list/2,
    list_to_heap/2, is_heap/1
]).
:- autoload(library(error)).

/* A heap gives out pairs of a key and a value, those with the smallest keys in the
 * standard order first. Of equal keys the last that came in is the first to leave.
 * It is heap(Tree, Size), where Tree is nil or t(Value, Key, Trees), and no key of
 * Trees is smaller than Key. */
empty_heap(heap(nil, 0)).
singleton_heap(heap(t(Value, Key, []), 1), Key, Value).
heap_size(heap(_, Size), Size).
min_of_heap(heap(t(Value, Key, _), _), Key, Value).
min_of_heap(Heap, Key1, Value1, Key2, Value2) :-
    get_from_heap(Heap, Key1, Value1, Rest), min_of_heap(Rest, Key2, Value2).

add_to_heap(heap(Tree0, Size0), Key, Value, heap(Tree, Size)) :-
    Size is Size0 + 1, meld(Tree0, t(Value, Key, []), Tree).
merge_heaps(heap(Tree1, Size1), heap(Tree2, Size2), heap(Tree, Size)) :-
    Size is Size1 + Size2, meld(Tree1, Tree2, Tree).
get_from_heap(heap(t(Value, Key, Trees), Size0), Key, Value, heap(Tree, Size)) :-
    Size is Size0 - 1, meld_all(Trees, Tree).

meld(nil, Tree, Tree) :- !.
meld(Tree, nil, Tree) :- !.
meld(t(Value1, Key1, Trees1), t(Value2, Key2, Trees2), Tree) :-
    (   Key1 @< Key2
    ->  Tree = t(Value1, Key1, [t(Value2, Key2, Trees2)|Trees1])
    ;   Tree = t(Value2, Key2, [t(Value1, Key1, Trees1)|Trees2]) ).

/* First each two neighbours, then their results from the last on. In this way a
 * sequence of operations takes logarithmic time for each on the average. */
meld_all([], nil).
meld_all([Tree|Trees], Whole) :- meld_neighbours(Trees, Tree, Whole).
meld_neighbours([], Tree, Tree).
meld_neighbours([Tree2|Trees], Tree1, Whole) :-
    meld(Tree1, Tree2, Two), meld_all(Trees, Others), meld(Two, Others, Whole).

/* Take out the first pair in the heap's order that unifies with Key and Value. */
delete_from_heap(Heap0, Key, Value, Heap) :-
    get_from_heap(Heap0, Key0, Value0, Heap1),
    (   Key0-Value0 = Key-Value
    ->  Heap = Heap1
    ;   delete_from_heap(Heap1, Key, Value, Heap2),
        add_to_heap(Heap2, Key0, Value0, Heap) ).

heap_to_list(heap(Tree, _), Pairs) :- in_order(Tree, Pairs).
in_order(nil, []).
in_order(t(Value, Key, Trees), [Key-Value|Pairs]) :- meld_all(Trees, Tree), in_order(Tree, Pairs).

list_to_heap(Pairs, Heap) :- empty_heap(Empty), add_pairs(Pairs, Empty, Heap).
add_pairs(Pairs, _, _) :- var(Pairs), !, instantiation_error(Pairs).
add_pairs([], Heap, Heap).
add_pairs([Key-Value|Pairs], Heap0, Heap) :-
    add_to_heap(Heap0, Key, Value, Heap1), add_pairs(Pairs, Heap1, Heap).

is_heap(Heap) :-
    nonvar(Heap), Heap = heap(Tree, Size), integer(Size), nonvar(Tree),
    (   Tree == nil
    ->  Size =:= 0
    ;   Tree = t(_, Key, Trees), Size > 0, are_trees(Trees, Key) ).
are_trees(Trees, _) :- var(Trees), !, fail.
are_trees([], _).
are_trees([Tree|Trees], Above) :-
    nonvar(Tree), Tree = t(_, Key, Inner), \+ Key @< Above,
    are_trees(Inner, Key), are_trees(Trees, Above).
