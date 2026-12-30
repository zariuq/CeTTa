/* Sorting by a predicate, and by the alphabet of a language. */
:- module(sort, [predsort/3, locale_sort/2]).
:- autoload(library(error)).
:- autoload(library(pairs)).
:- meta_predicate predsort(3, +, -).

/* predsort(:Order, +List, -Sorted): call(Order, Delta, A, B) gives <, > or =.
 * Of two elements that are =, the first is kept. */
predsort(Order, List, Sorted) :-
    must_be(list, List),
    length(List, N),
    predsort(N, Order, List, _, Sorted0), !,
    Sorted = Sorted0.

predsort(0, _, List, List, []) :- !.
predsort(1, _, [X|List], List, [X]) :- !.
predsort(2, Order, [X,Y|List], List, Sorted) :- !,
    call(Order, Delta, X, Y), !, pair(Delta, X, Y, Sorted).
predsort(N, Order, List0, List, Sorted) :-
    Half is N//2, Rest is N-Half,
    predsort(Half, Order, List0, List1, Left),
    predsort(Rest, Order, List1, List, Right),
    merge_by(Left, Right, Order, Sorted).

pair(<, X, Y, [X,Y]).
pair(>, X, Y, [Y,X]).
pair(=, X, _, [X]).

merge_by([], Right, _, Right) :- !.
merge_by(Left, [], _, Left) :- !.
merge_by([X|Left], [Y|Right], Order, Sorted) :-
    call(Order, Delta, X, Y), !,
    merge_by(Delta, X, Left, Y, Right, Order, Sorted).
merge_by(<, X, Left, Y, Right, Order, [X|Sorted]) :- merge_by(Left, [Y|Right], Order, Sorted).
merge_by(>, X, Left, Y, Right, Order, [Y|Sorted]) :- merge_by([X|Left], Right, Order, Sorted).
merge_by(=, X, Left, _, Right, Order, Sorted) :- merge_by([X|Left], Right, Order, Sorted).

/* Texts that the locale does not distinguish keep their order. */
locale_sort(List, Sorted) :-
    keys(List, Pairs), keysort(Pairs, SortedPairs), pairs_values(SortedPairs, Sorted).
keys([], []).
keys([Text|Texts], [Key-Text|Pairs]) :- collation_key(Text, Key), keys(Texts, Pairs).
