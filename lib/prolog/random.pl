/* Random numbers, and random choices from lists. */
:- module(random, [random/1, random_between/3, random/3, getrand/1, setrand/1,
                   maybe/0, maybe/1, maybe/2, random_member/2, random_select/3, random_subseq/3,
                   randseq/3, randset/3, random_permutation/2, random_perm2/4, random_numlist/4]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(pairs)).

random(X) :- X is random_float.
random_between(Low, High, X) :-
    ( integer(Low), integer(High) -> true ; must_be(integer, Low), must_be(integer, High) ),
    High >= Low, X is Low+random(High-Low+1).
random(Low, High, X) :-
    (   integer(Low), integer(High) -> X is Low+random(High-Low)
    ;   must_be(number, Low), must_be(number, High), X is Low+(High-Low)*random_float
    ).

getrand(State) :- random_property(state(State)).
setrand(State) :-
    (   nonvar(State), State = rand(A, B, C)
    ->  Seed is (A<<30)+(B<<15)+C, set_random(seed(Seed))
    ;   set_random(state(State))
    ).

/* True with the probability 1/2, P or K/N. */
maybe :- random(2) =:= 0.
maybe(P) :- must_be(between(0.0, 1.0), P), random_float < P.
maybe(K, N) :-
    must_be(nonneg, K), must_be(nonneg, N),
    ( K =< N -> true ; domain_error(not_less_than_zero, N-K) ),
    random(N) < K.

random_member(X, List) :- List \== [], length(List, N), I is random(N), nth0(I, List, X).

/* Takes an element out of List, or puts it into Rest. */
random_select(X, List, Rest) :-
    (   \+ is_list(List), is_list(Rest) -> length(Rest, Least), N is Least+1
    ;   must_be(list, List), length(List, N), N > 0
    ),
    I is random(N), nth0(I, List, X, Rest).

/* Backwards it merges the two lists, and fails if the coin asks for an
 * element that is not there. */
random_subseq([], [], []).
random_subseq([X|Xs], Chosen, Others) :-
    (   maybe -> Chosen = [X|Chosen1], random_subseq(Xs, Chosen1, Others)
    ;   Others = [X|Others1], random_subseq(Xs, Chosen, Others1)
    ).

randseq(K, N, List) :- randset(K, N, Set), random_permutation(Set, List).

/* K different numbers of 1..N in their order. A few are drawn until there
 * are enough, many are chosen on the way from 1 to N. */
randset(K, N, Set) :-
    must_be(nonneg, K), K =< N, must_be(integer, N),
    ( 4*K < N -> draw(K, N, [], Set) ; walk(K, N, 1, Set) ).
draw(Missing, N, Set0, Set) :-
    (   Missing =:= 0 -> Set = Set0
    ;   numbers(Missing, N, Set0, Numbers), sort(Numbers, Set1), length(Set1, Found),
        length(Set0, Before), Missing1 is Missing+Before-Found, draw(Missing1, N, Set1, Set)
    ).
numbers(I, N, Numbers0, Numbers) :-
    (   I =:= 0 -> Numbers = Numbers0
    ;   X is 1+random(N), I1 is I-1, numbers(I1, N, [X|Numbers0], Numbers)
    ).
walk(K, N, I, Set) :-
    (   K =:= 0 -> Set = []
    ;   I1 is I+1,
        (   random(N-I+1) < K -> Set = [I|Set1], K1 is K-1, walk(K1, N, I1, Set1)
        ;   walk(K, N, I1, Set)
        )
    ).

random_permutation(List, Permutation) :-
    (   \+ is_list(List), is_list(Permutation) -> permuted(Permutation, List)
    ;   must_be(list, List), permuted(List, Permutation)
    ).
permuted(List, Permutation) :-
    numbered(List, Pairs), keysort(Pairs, Sorted), pairs_values(Sorted, Permutation).
numbered([], []).
numbered([X|Xs], [Key-X|Pairs]) :- Key is random_float, numbered(Xs, Pairs).

random_perm2(A, B, X, Y) :- ( maybe -> X = A, Y = B ; X = B, Y = A ).

/* Each number of Low..High with the probability P. */
random_numlist(P, Low, High, List) :-
    must_be(between(0.0, 1.0), P), must_be(integer, Low), must_be(integer, High),
    chosen(Low, High, P, List).
chosen(I, High, P, List) :-
    (   I > High -> List = []
    ;   I1 is I+1,
        ( random_float < P -> List = [I|List1], chosen(I1, High, P, List1) ; chosen(I1, High, P, List) )
    ).
