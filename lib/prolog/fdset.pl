/* A domain is an ordered list of disjoint integer intervals. Adjacent
 * intervals coalesce, so complement and intersection visit only endpoints.
 * Enumeration descends into an interval only when a value is requested. */
:- module(fdset, [is_fdset/1, empty_fdset/1, empty_interval/2, fdset_parts/4, fdset_interval/3,
                  fdset_singleton/2, fdset_min/2, fdset_max/2, fdset_size/2, list_to_fdset/2,
                  fdset_to_list/2, range_to_fdset/2, fdset_to_range/2, fdset_add_element/3,
                  fdset_del_element/3, fdset_disjoint/2, fdset_intersect/2, fdset_intersection/3,
                  fdset_member/2, fdset_eq/2, fdset_subset/2, fdset_subtract/3, fdset_complement/2,
                  fdset_union/2, fdset_union/3, op(450, xfx, ..),
                  set_max/2, set_size/2, set_to_list/2, set_without/3, set_union/2, set_union/3,
                  set_intersection/3, set_intersect/2, set_complement/2, set_subtract/3]).
:- autoload(library(error), [domain_error/2, instantiation_error/1, must_be/2]).
:- autoload(library(lists), [reverse/2]).

/* The names with set_ are for arguments that are known to be sets. Those with fdset_ look at the beginning
 * first: an unbound set is an error, and what is no set fails. */
given(Set) :- ( var(Set) -> instantiation_error(Set) ; begins_as_set(Set) ).
given(A, B) :-
    ( var(A) -> true ; begins_as_set(A) ), ( var(B) -> true ; begins_as_set(B) ),
    ( var(A) -> instantiation_error(A) ; var(B) -> instantiation_error(B) ; true ).
begins_as_set(Set) :- ( Set == [] -> true ; Set = [I|_], interval(I, _, _) ).

/* before(A, B): the bound A is below the bound B. lower/3 and higher/3 choose between two bounds. */
before(A, B) :-
    ( integer(A), integer(B) -> A < B ; integer(A) -> B == sup ; A == inf -> B \== inf ; fail ).
lower(A, B, C) :- ( before(B, A) -> C = B ; C = A ).
higher(A, B, C) :- ( before(A, B) -> C = B ; C = A ).
/* There is a number between the two. */
apart(High, Low) :- integer(High), integer(Low), High+1 < Low.

is_fdset(Set) :- is_list(Set), well_formed(Set, none).
well_formed([], _).
well_formed([I|Is], Before) :-
    interval(I, Low, High), ( Before == none -> true ; apart(Before, Low) ), well_formed(Is, High).
interval(I, Low, High) :-
    nonvar(I), I = Low-High, ( integer(Low) ; Low == inf ), ( integer(High) ; High == sup ), !,
    \+ before(High, Low).

/* range_to_fdset(+Range, -Set): a range is a number, Low..High, {A, B, ...}, a union of ranges with \/ or
 * all but a range with \ . */
range_to_fdset(Range, Set) :-
    ( ground(Range) -> true ; instantiation_error(Range) ), parts(Range, Range, Parts, []), set_union(Parts, Set).
parts(Range, Whole, Parts0, Parts) :-
    (   integer(Range) -> Parts0 = [[Range-Range]|Parts]
    ;   Range = Low..High, ( integer(Low) ; Low == inf ), ( integer(High) ; High == sup )
    ->  ( before(High, Low) -> Parts0 = Parts ; Parts0 = [[Low-High]|Parts] )
    ;   Range = A \/ B -> parts(A, Whole, Parts0, Parts1), parts(B, Whole, Parts1, Parts)
    ;   Range = {Elements} -> elements(Elements, Whole, Parts0, Parts)
    ;   Range = (\ A) -> parts(A, Whole, Sets, []), set_union(Sets, Set), set_complement(Set, Rest), Parts0 = [Rest|Parts]
    ;   domain_error(clpfd_domain, Whole)
    ).
elements(E, Whole, Parts0, Parts) :-
    (   integer(E) -> Parts0 = [[E-E]|Parts]
    ;   E = (A, B) -> elements(A, Whole, Parts0, Parts1), elements(B, Whole, Parts1, Parts)
    ;   domain_error(clpfd_domain, Whole)
    ).
fdset_to_range(Set, Range) :- given(Set), range_of(Set, Range).
range_of([], 1..0).
range_of([I|Is], Range) :- interval_range(I, First), range_of(Is, First, Range).
range_of([], Range, Range).
range_of([I|Is], Before, Range) :- interval_range(I, Next), range_of(Is, Before \/ Next, Range).
interval_range(Low-High, Range) :- ( Low == High -> Range = Low ; Range = Low..High ).

list_to_fdset(List, Set) :-
    must_be(list, List), must_be(list(integer), List), sort(List, Sorted), of_sorted(Sorted, Set).
of_sorted([], []).
of_sorted([N|Ns], [N-High|Set]) :- run_of(Ns, N, High, Rest), of_sorted(Rest, Set).
run_of([N|Ns], Before, High, Rest) :- N =:= Before+1, !, run_of(Ns, N, High, Rest).
run_of(Ns, High, High, Ns).
fdset_to_list(Set, List) :- given(Set), set_to_list(Set, List).
set_to_list(Set, List) :- set_size(Set, N), integer(N), findall(X, element_of(Set, X), List).

/* fdset_member(?X, +Set): one after the other if X is unbound; the set has to be finite then. */
fdset_member(X, Set) :-
    (   integer(X) -> given(Set), has_element(Set, X)
    ;   var(X), given(Set), set_size(Set, N), integer(N), element_of(Set, X)
    ).
has_element([Low-High|Is], X) :-
    ( integer(High), X > High -> has_element(Is, X) ; Low == inf -> true ; X >= Low ).
element_of([Low-High|Is], X) :-
    (   Is == [] -> element_between(Low, High, X)
    ;   ( element_between(Low, High, X) ; element_of(Is, X) )
    ).
element_between(Low, High, X) :- ( High == sup -> between(Low, inf, X) ; between(Low, High, X) ).
descending(Set, X) :- reverse(Set, Intervals), down(Intervals, X).
down([Low-High|Is], X) :-
    ( Span is High-Low, between(0, Span, K), X is High-K ; down(Is, X) ).

empty_fdset([]).
/* No number is inf or sup, so nothing lies between inf and inf. */
empty_interval(Low, High) :-
    (   Low = inf, High = inf -> true
    ;   ( Low == sup ; High == inf ) -> true
    ;   High == sup -> Low = sup
    ;   Low \== inf, Low > High
    ).
/* Of a new set an unbound lower end becomes inf, and an unbound upper one sup. */
fdset_interval(Set, Low, High) :- ends(Set, Low, High), Set = [I], interval(I, Low, High).
ends(Set, Low, High) :-
    ( var(Set) -> Set = [Low-High|_], ( var(Low) -> Low = inf ; true ), ( var(High) -> High = sup ; true ) ; true ).
fdset_singleton(Set, X) :- ( integer(X) -> Set = [X-X] ; nonvar(Set), Set = [I], interval(I, Y, Z), Y == Z, X = Y ).

% Image under x -> S*x + K, with S = 1 or -1. Both maps preserve
% adjacency and gaps. Reflection reverses the order of the intervals.
affine(Set, 1, K, Image) :- translate(Set, K, Image).
affine(Set, -1, K, Image) :- reflect(Set, K, [], Image).
translate([], _, []).
translate([L-H|Xs], K, [A-B|Ys]) :-
    ( L == inf -> A = inf ; A is L+K ),
    ( H == sup -> B = sup ; B is H+K ),
    translate(Xs, K, Ys).
reflect([], _, Acc, Acc).
reflect([L-H|Xs], K, Acc, Image) :-
    ( H == sup -> A = inf ; A is K-H ),
    ( L == inf -> B = sup ; B is K-L ),
    reflect(Xs, K, [A-B|Acc], Image).

/* fdset_parts(?Set, ?Low, ?High, ?Rest): the first interval and the others. */
fdset_parts(Set, Low, High, Rest) :-
    ( var(Set) -> ends(Set, Low, High), ( var(Rest) -> Rest = [] ; true ) ; true ),
    Set = [Low-High|Rest], is_fdset(Set).
fdset_min(Set, Min) :- ( var(Set) -> instantiation_error(Set) ; Set = [I|_], interval(I, Min, _) ).
fdset_max(Set, Max) :- given(Set), set_max(Set, Max).
set_max([_-High|Is], Max) :- ( Is == [] -> Max = High ; set_max(Is, Max) ).
fdset_size(Set, Size) :- given(Set), set_size(Set, Size).
set_size(Set, Size) :- size_from(Set, 0, Size).
size_from([], Size, Size).
size_from([Low-High|Is], Size0, Size) :-
    (   integer(Low), integer(High)
    ->  Next is Size0+High-Low+1, size_from(Is, Next, Size)
    ;   Size = sup
    ).

fdset_union(A, B, Set) :- given(A, B), set_union(A, B, Set).
set_union([], Set, Set) :- !.
set_union(Set, [], Set) :- !.
set_union([A-B|Is], [C-D|Js], Set) :-
    ( before(C, A) -> grown(Js, C, D, [A-B|Is], Set) ; grown(Is, A, B, [C-D|Js], Set) ).
/* grown(+Is, +Low, +High, +Js, -Set): the first interval takes in all that touches it. */
grown(Is, Low, High, Js, Set) :-
    (   Js = [C-D|Js1], \+ apart(High, C) -> higher(High, D, High1), grown(Js1, Low, High1, Is, Set)
    ;   Is = [C-D|Is1], \+ apart(High, C) -> higher(High, D, High1), grown(Is1, Low, High1, Js, Set)
    ;   Set = [Low-High|Set1], set_union(Is, Js, Set1)
    ).
/* fdset_union(+Sets, -Set): each two of them, until one is left. */
fdset_union(Sets, Set) :- all_given(Sets), set_union(Sets, Set).
all_given([]).
all_given([S|Ss]) :- given(S), all_given(Ss).
set_union([], []).
set_union([S|Ss], Set) :- ( Ss == [] -> Set = S ; in_pairs([S|Ss], Ts), set_union(Ts, Set) ).
in_pairs([A, B|Ss], [C|Ts]) :- !, set_union(A, B, C), in_pairs(Ss, Ts).
in_pairs(Ss, Ss).

fdset_intersection(A, B, Set) :- given(A, B), set_intersection(A, B, Set).
set_intersection([], _, []) :- !.
set_intersection(_, [], []) :- !.
set_intersection([A-B|Is], [C-D|Js], Set) :-
    higher(A, C, Low), lower(B, D, High),
    ( before(High, Low) -> Set = Set1 ; Set = [Low-High|Set1] ),
    (   before(B, D) -> set_intersection(Is, [C-D|Js], Set1)
    ;   set_intersection([A-B|Is], Js, Set1)
    ).

fdset_complement(Set, Rest) :- given(Set), set_complement(Set, Rest).
set_complement(Set, Rest) :- gaps(Set, inf, Rest).
gaps([], Low, [Low-sup]).
gaps([A-B|Is], Low, Rest) :-
    (   A == inf -> Rest = Rest1
    ;   High is A-1, ( before(High, Low) -> Rest = Rest1 ; Rest = [Low-High|Rest1] )
    ),
    ( B == sup -> Rest1 = [] ; Low1 is B+1, gaps(Is, Low1, Rest1) ).

fdset_subtract(A, B, Set) :- given(A, B), set_subtract(A, B, Set).
set_subtract(A, B, Set) :- set_complement(B, Rest), set_intersection(A, Rest, Set).
fdset_add_element(Set0, X, Set) :- integer(X), given(Set0), set_union(Set0, [X-X], Set).
fdset_del_element(Set0, X, Set) :- given(Set0), set_without(Set0, X, Set).
set_without(Set0, X, Set) :- ( without(Set0, X, Set1) -> Set = Set1 ; Set = Set0 ).
/* without(+Set0, +X, -Set) fails if X is no element. */
without([A-B|Is], X, Set) :-
    (   integer(B), X > B -> Set = [A-B|Set1], without(Is, X, Set1)
    ;   ( A == inf -> true ; X >= A ),
        ( X == A -> Set = Set1 ; B1 is X-1, Set = [A-B1|Set1] ),
        ( X == B -> Set1 = Is ; A1 is X+1, Set1 = [A1-B|Is] )
    ).

fdset_eq(A, B) :- is_fdset(A), A == B.
fdset_subset(A, B) :- given(A, B), set_intersection(A, B, A).
/* The empty set has nothing in common with any other. */
fdset_intersect(A, B) :- A \== [], B \== [], given(A, B), set_intersect(A, B).
set_intersect(A, B) :- set_intersection(A, B, [_|_]).
fdset_disjoint(A, B) :- \+ fdset_intersect(A, B).
