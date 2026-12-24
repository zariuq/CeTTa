:- module(ordsets, [is_ordset/1, ord_empty/1, list_to_ord_set/2, ord_memberchk/2, ord_seteq/2,
                    ord_subset/2, ord_disjoint/2, ord_intersect/2,
                    ord_add_element/3, ord_del_element/3, ord_selectchk/3, ord_range/4,
                    ord_union/2, ord_union/3, ord_union/4, ord_intersection/2, ord_intersection/3,
                    ord_intersection/4, ord_intersect/3, ord_subtract/3, ord_symdiff/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).

% An ordered set is a list in standard order without duplicates.
is_ordset(Set) :- is_list(Set), sort(Set, Sorted), Set == Sorted.
ord_empty([]).
list_to_ord_set(List, Set) :- sort(List, Set).
ord_seteq(Xs, Ys) :- Xs == Ys.

ord_memberchk(X, [Y|Ys]) :-
    compare(Order, X, Y),
    ( Order = (=) -> true ; Order = (>) -> ord_memberchk(X, Ys) ).

% One merge serves all operations on two sets. Three flags say whether it keeps what is only in
% the first, what is in both, and what is only in the second.
ord_union(Xs, Ys, Zs) :- merge(Xs, Ys, yes, yes, yes, Zs).
ord_intersection(Xs, Ys, Zs) :- merge(Xs, Ys, no, yes, no, Zs).
ord_subtract(Xs, Ys, Zs) :- merge(Xs, Ys, yes, no, no, Zs).
ord_symdiff(Xs, Ys, Zs) :- merge(Xs, Ys, yes, no, yes, Zs).

merge([], Ys, _, _, Second, Zs) :- !, rest(Second, Ys, Zs).
merge(Xs, [], First, _, _, Zs) :- !, rest(First, Xs, Zs).
merge([X|Xs], [Y|Ys], First, Both, Second, Zs) :-
    compare(Order, X, Y),
    ( Order = (<) -> keep(First, X, Zs, More), merge(Xs, [Y|Ys], First, Both, Second, More)
    ; Order = (>) -> keep(Second, Y, Zs, More), merge([X|Xs], Ys, First, Both, Second, More)
    ; keep(Both, X, Zs, More), merge(Xs, Ys, First, Both, Second, More) ).
keep(yes, X, [X|Zs], Zs).
keep(no, _, Zs, Zs).
rest(yes, Zs, Zs).
rest(no, _, []).

ord_subset(Xs, Ys) :- ord_subtract(Xs, Ys, []).
ord_disjoint(Xs, Ys) :- \+ ord_intersect(Xs, Ys).
ord_intersect([X|Xs], [Y|Ys]) :-
    compare(Order, X, Y),
    ( Order = (=) -> true
    ; Order = (<) -> ord_intersect(Xs, [Y|Ys])
    ; ord_intersect([X|Xs], Ys) ).
ord_intersect(Xs, Ys, Zs) :- ord_intersection(Xs, Ys, Zs).
ord_add_element(Xs, X, Ys) :- ord_union(Xs, [X], Ys).
ord_del_element(Xs, X, Ys) :- ord_subtract(Xs, [X], Ys).

% Also what is new in the second set.
ord_union(Xs, Ys, Zs, New) :- ord_union(Xs, Ys, Zs), ord_subtract(Ys, Xs, New).
ord_intersection(Xs, Ys, Zs, New) :- ord_intersection(Xs, Ys, Zs), ord_subtract(Ys, Xs, New).

ord_union(Sets, Union) :- append(Sets, All), sort(All, Union).
ord_intersection(Sets, Common) :-
    must_be(list, Sets), maplist(must_be(list), Sets),
    Sets = [Set|Others], common(Others, Set, Common).
common([], Common, Common).
common([Set|Sets], Xs, Common) :- ord_intersection(Xs, Set, Ys), common(Sets, Ys, Common).

% Takes X out of the first set or, if only the second is known, puts it in there.
ord_selectchk(X, Xs, Ys) :-
    ( is_list(Xs) -> ord_memberchk(X, Xs), ord_del_element(Xs, X, Ys)
    ; \+ ord_memberchk(X, Ys), ord_add_element(Ys, X, Xs) ).

ord_range([], _, _, []).
ord_range([X|Xs], Min, Max, Range) :-
    ( X @< Min -> ord_range(Xs, Min, Max, Range) ; up_to([X|Xs], Max, Range) ).
up_to([], _, []).
up_to([X|Xs], Max, Range) :-
    ( X @> Max -> Range = [] ; Range = [X|More], up_to(Xs, Max, More) ).
