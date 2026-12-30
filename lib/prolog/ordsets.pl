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

% The fourth element tells whether X can be among the first four, and the second in which half.
ord_memberchk(X, [Y1,Y2,Y3,Y4|Ys]) =>
    compare(Order4, X, Y4),
    (   Order4 = (>) -> ord_memberchk(X, Ys)
    ;   Order4 = (<) -> compare(Order2, X, Y2), ( Order2 = (>) -> X == Y3 ; Order2 = (<) -> X == Y1 ; true )
    ;   true
    ).
ord_memberchk(X, [Y1,Y2|Ys]) =>
    compare(Order2, X, Y2),
    ( Order2 = (>) -> ord_memberchk(X, Ys) ; Order2 = (<) -> X == Y1 ; true ).
ord_memberchk(X, [Y|Ys]) => ( X == Y -> true ; X @> Y, ord_memberchk(X, Ys) ).
ord_memberchk(_, _) => fail.

% A first set that is no list, and for the union also a second one, has no rule.
ord_union([], Ys, Zs) => Zs = Ys.
ord_union([X|Xs], [], Zs) => Zs = [X|Xs].
ord_union([X|Xs], [Y|Ys], Zs) =>
    compare(Order, X, Y),
    ( Order = (<) -> Zs = [X|More], ord_union(Xs, [Y|Ys], More)
    ; Order = (>) -> Zs = [Y|More], ord_union([X|Xs], Ys, More)
    ; Zs = [X|More], ord_union(Xs, Ys, More) ).

ord_subtract(Xs, [], Zs) => Zs = Xs.
ord_subtract([], _, Zs) => Zs = [].
ord_subtract([X|Xs], Ys, Zs) => subtract(Ys, X, Xs, Zs).
subtract([], X, Xs, [X|Xs]).
subtract([Y|Ys], X, Xs, Zs) :-
    compare(Order, X, Y),
    ( Order = (<) -> Zs = [X|More], subtract_after(Xs, Y, Ys, More)
    ; Order = (>) -> subtract(Ys, X, Xs, Zs)
    ; ord_subtract(Xs, Ys, Zs) ).
subtract_after([], _, _, []).
subtract_after([X|Xs], Y, Ys, Zs) :- subtract([Y|Ys], X, Xs, Zs).

% If nothing is to be common, the first common element decides.
ord_intersection(Xs, Ys, Zs) :- ( Zs == [] -> ord_disjoint(Xs, Ys) ; intersection(Xs, Ys, Zs) ).
intersection([], _, []).
intersection([X|Xs], Ys, Zs) :- in_both(Ys, X, Xs, Zs).
in_both([], _, _, []).
in_both([Y|Ys], X, Xs, Zs) :-
    compare(Order, X, Y),
    ( Order = (<) -> intersection(Xs, [Y|Ys], Zs)
    ; Order = (>) -> in_both(Ys, X, Xs, Zs)
    ; Zs = [X|More], intersection(Xs, Ys, More) ).

ord_symdiff([], Ys, Ys).
ord_symdiff([X|Xs], Ys, Zs) :- in_one(Ys, X, Xs, Zs).
in_one([], X, Xs, [X|Xs]).
in_one([Y|Ys], X, Xs, Zs) :-
    compare(Order, X, Y),
    ( Order = (<) -> Zs = [X|More], ord_symdiff(Xs, [Y|Ys], More)
    ; Order = (>) -> Zs = [Y|More], in_one(Ys, X, Xs, More)
    ; ord_symdiff(Xs, Ys, Zs) ).

ord_subset([], _).
ord_subset([X|Xs], [Y|Ys]) :-
    compare(Order, X, Y),
    ( Order = (=) -> ord_subset(Xs, Ys)
    ; Order = (>) -> ord_subset([X|Xs], Ys) ).
ord_disjoint(Xs, Ys) :- \+ ord_intersect(Xs, Ys).
ord_intersect([X|Xs], [Y|Ys]) :-
    compare(Order, X, Y),
    ( Order = (=) -> true
    ; Order = (<) -> ord_intersect(Xs, [Y|Ys])
    ; ord_intersect([X|Xs], Ys) ).
ord_intersect(Xs, Ys, Zs) :- ord_intersection(Xs, Ys, Zs).

ord_add_element([], X, [X]).
ord_add_element([Y|Ys], X, Zs) :-
    compare(Order, X, Y),
    ( Order = (<) -> Zs = [X, Y|Ys]
    ; Order = (>) -> Zs = [Y|More], ord_add_element(Ys, X, More)
    ; Zs = [Y|Ys] ).
ord_del_element([], _, []).
ord_del_element([Y|Ys], X, Zs) :-
    compare(Order, X, Y),
    ( Order = (<) -> Zs = [Y|Ys]
    ; Order = (>) -> Zs = [Y|More], ord_del_element(Ys, X, More)
    ; Zs = Ys ).

% Also what is only in the second set.
ord_union([], Ys, Ys, Ys).
ord_union([X|Xs], Ys, Zs, New) :- union_new(Ys, X, Xs, Zs, New).
union_new([], X, Xs, [X|Xs], []).
union_new([Y|Ys], X, Xs, Zs, New) :-
    compare(Order, X, Y),
    ( Order = (<) -> Zs = [X|More], union_new_after(Xs, Y, Ys, More, New)
    ; Order = (>) -> Zs = [Y|More], New = [Y|New1], union_new(Ys, X, Xs, More, New1)
    ; Zs = [X|More], ord_union(Xs, Ys, More, New) ).
union_new_after([], Y, Ys, [Y|Ys], [Y|Ys]).
union_new_after([X|Xs], Y, Ys, Zs, New) :- union_new([Y|Ys], X, Xs, Zs, New).

ord_intersection([], Ys, [], Ys) :- !.
ord_intersection([X|Xs], Ys, Zs, New) :- in_both_new(Ys, X, Xs, Zs, New).
in_both_new([], _, _, [], []) :- !.
in_both_new([Y|Ys], X, Xs, Zs, New) :-
    compare(Order, X, Y),
    ( Order = (<) -> in_both_new_after(Xs, Y, Ys, Zs, New)
    ; Order = (>) -> New = [Y|New1], in_both_new(Ys, X, Xs, Zs, New1)
    ; Zs = [X|More], ord_intersection(Xs, Ys, More, New) ).
in_both_new_after([], Y, Ys, [], [Y|Ys]).
in_both_new_after([X|Xs], Y, Ys, Zs, New) :- in_both_new([Y|Ys], X, Xs, Zs, New).

% The elements of several sets are sorted together. The union of two halves finds what is no list.
ord_union([], Union) => Union = [].
ord_union([Set], Union) => Union = Set.
ord_union(Sets, Union), is_list(Sets), maplist(is_list, Sets) => append(Sets, All), sort(All, Union).
ord_union([Set|Sets], Union) => must_be(list, Sets), length([Set|Sets], N), of_halves(N, [Set|Sets], _, Union).
of_halves(1, [Set|Rest], Rest, Set) :- !.
of_halves(N, Sets, Rest, Union) :-
    N1 is N//2, N2 is N-N1,
    of_halves(N1, Sets, Rest1, Union1), of_halves(N2, Rest1, Rest, Union2), ord_union(Union1, Union2, Union).
ord_intersection(Sets, Common) :-
    must_be(list, Sets), maplist(must_be(list), Sets),
    Sets = [Set|Others], common(Others, Set, Common).
common([], Common, Common).
common([Set|Sets], Xs, Common) :- ord_intersection(Xs, Set, Ys), common(Sets, Ys, Common).

% Takes X out of the first set or, if only the second is known, puts it in there.
ord_selectchk(X, [Y|Xs], [Y|Ys]) :- X @> Y, !, ord_selectchk(X, Xs, Ys).
ord_selectchk(X, [X|Xs], Xs) :- ( Xs = [Next|_] -> X @< Next ; Xs = [] ).

ord_range(Set, Min, Max, Range), is_list(Set) => from(Set, Min, Rest), up_to(Rest, Max, Range).
from([X1,X2,X3,X4|Xs], Min, Rest) =>
    (   X4 @< Min -> from(Xs, Min, Rest)
    ;   X2 @< Min -> ( X3 @< Min -> Rest = [X4|Xs] ; Rest = [X3,X4|Xs] )
    ;   X1 @< Min -> Rest = [X2,X3,X4|Xs]
    ;   Rest = [X1,X2,X3,X4|Xs]
    ).
from([X1,X2|Xs], Min, Rest) =>
    ( X2 @< Min -> from(Xs, Min, Rest) ; X1 @< Min -> Rest = [X2|Xs] ; Rest = [X1,X2|Xs] ).
from([X], Min, Rest), X @< Min => Rest = [].
from(Xs, _, Rest) => Rest = Xs.
up_to([X1,X2,X3,X4|Xs], Max, Range) =>
    (   X4 @=< Max -> Range = [X1,X2,X3,X4|More], up_to(Xs, Max, More)
    ;   X2 @=< Max -> ( X3 @=< Max -> Range = [X1,X2,X3] ; Range = [X1,X2] )
    ;   X1 @=< Max -> Range = [X1]
    ;   Range = []
    ).
up_to([X1,X2|Xs], Max, Range) =>
    ( X2 @=< Max -> Range = [X1,X2|More], up_to(Xs, Max, More) ; X1 @=< Max -> Range = [X1] ; Range = [] ).
up_to([X], Max, Range), X @=< Max => Range = [X].
up_to(_, _, Range) => Range = [].
