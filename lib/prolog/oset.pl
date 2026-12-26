/* The older names of the operations on ordered sets. */
:- module(oset, [
    oset_is/1, oset_union/3, oset_int/3, oset_diff/3, oset_dunion/2, oset_dint/2, oset_power/2,
    oset_addel/3, oset_delel/3]).
:- autoload(library(ordsets), [
    is_ordset/1, ord_union/2, ord_union/3, ord_intersection/2, ord_intersection/3, ord_subtract/3,
    ord_add_element/3, ord_del_element/3]).
:- autoload(library(lists), [reverse/2]).

oset_is(Set) :- is_ordset(Set).
oset_union(Set1, Set2, Union) :- ord_union(Set1, Set2, Union).
oset_int(Set1, Set2, Common) :- ord_intersection(Set1, Set2, Common).
oset_diff(Set1, Set2, Rest) :- ord_subtract(Set1, Set2, Rest).
oset_dunion(Sets, Union) :- ord_union(Sets, Union).
oset_dint(Sets, Common) :- ord_intersection(Sets, Common).
oset_addel(Set0, Element, Set) :- ord_add_element(Set0, Element, Set).
oset_delel(Set0, Element, Set) :- ord_del_element(Set0, Element, Set).

/* oset_power(+Set, -Subsets): the ordered set of all subsets. */
oset_power(Set, Subsets) :-
    reverse(Set, Elements), subsets(Elements, [[]], Subsets0), sort(Subsets0, Subsets).
subsets([], Subsets, Subsets).
subsets([Element|Elements], Subsets0, Subsets) :-
    each_with(Subsets0, Element, Subsets1, Subsets0), subsets(Elements, Subsets1, Subsets).
each_with([], _, Rest, Rest).
each_with([Subset|Subsets], Element, [[Element|Subset]|More], Rest) :-
    each_with(Subsets, Element, More, Rest).
