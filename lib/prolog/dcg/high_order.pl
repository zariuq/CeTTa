:- module(dcg_high_order, [sequence//2, sequence//3, sequence//5, optional//2, foreach//2, foreach//3]).
:- autoload(library(lists)).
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

optional(Match, Default) --> ( Match -> [] ; Default ).

/* Element for each solution of Generator, with Separator between two. */
foreach(Generator, Element) --> foreach(Generator, Element, []).
foreach(Generator, Element, Separator) -->
    { findall(Element, Generator, Elements) }, each(Elements, Separator).
each([], _) --> [].
each([Element|Elements], Separator) --> Element, each_next(Elements, Separator).
each_next([], _) --> [].
each_next([Element|Elements], Separator) --> Separator, Element, each_next(Elements, Separator).
