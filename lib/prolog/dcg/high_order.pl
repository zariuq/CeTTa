:- module(dcg_high_order, [sequence//2, sequence//3, sequence//5, optional//2, foreach//2, foreach//3]).
:- autoload(library(ordsets), [ord_intersection/3]).
:- meta_predicate
    sequence(3, ?, ?, ?), sequence(3, //, ?, ?, ?), sequence(//, 3, //, //, ?, ?, ?),
    optional(//, //, ?, ?), foreach(0, //, ?, ?), foreach(0, //, //, ?, ?).

/* As many elements as there are, and fewer of them on backtracking. */
sequence(Element, List) --> elements(List, Element).
elements([X|Xs], Element) --> call(Element, X), elements(Xs, Element).
elements([], _) --> [].

/* The empty list is an answer only where no element begins. A separator
 * decides for the elements before it, and an element has to follow. */
sequence(Element, Separator, List) -->
    (   { List == [] } -> []
    ;   { List = [X|Xs] }, call(Element, X) *->
        (   { Xs == [] } -> []
        ;   Separator -> !, { Xs = [_|_] }, sequence(Element, Separator, Xs)
        ;   { Xs = [] }
        )
    ;   { List = [] }
    ).

sequence(Start, Element, Separator, End, List) -->
    Start, sequence(Element, Separator, List), End, !.

optional(Match, Default) --> ( Match -> [] ; Default, [] ).

/* Element for each solution of Generator, with Separator between two. The variables that they share with
 * Generator are replaced, in a separator by the solution before it; the others are the same everywhere. */
foreach(Generator, Element) --> foreach(Generator, Element, []).
foreach(Generator, Element, Separator) -->
    { term_variables(Generator, Inner), term_variables(Element-Separator, Outer),
      sort(Inner, A), sort(Outer, B), ord_intersection(A, B, Shared),
      findall(Shared, Generator, Instances) },
    each(Instances, Shared, Element-Separator).
each([], _, _) --> [].
each([Instance|Instances], Shared, Pair) -->
    { copy_term_nat(Shared, Pair, Instance, Element-Separator) }, call_dcg(Element),
    ( { Instances == [] } -> [] ; call_dcg(Separator), each(Instances, Shared, Pair) ).
