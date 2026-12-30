/* Variables over a finite set of integers, given as a list or by its ends, and
 * all_distinct/1 on them. Domains and propagation are those of library(clpfd);
 * a number may be given as an expression. */
:- module(clp_distinct, [vars_in/2, vars_in/3, all_distinct/1]).
:- use_module(library(clpfd), [(in_set)/2, empty_fdset/1, fdset_interval/3, list_to_fdset/2, op(_, _, _)]).
:- autoload(library(error), [must_be/2]).

vars_in(Xs, Values) :- integers(Values, Integers), list_to_fdset(Integers, Set), all_in(Xs, Set).
integers([], []).
integers([Value|Values], [Integer|Integers]) :- integer_of(Value, Integer), integers(Values, Integers).
integer_of(Value, Integer) :- Integer is Value, must_be(integer, Integer).

vars_in(Xs, Low, High) :-
    integer_of(Low, L), integer_of(High, H),
    ( L =< H -> fdset_interval(Set, L, H) ; empty_fdset(Set) ),
    all_in(Xs, Set).

all_in([], _).
all_in([X|Xs], Set) :- ( var(X) -> Y = X ; integer_of(X, Y) ), Y in_set Set, all_in(Xs, Set).

all_distinct(Xs) :- terms(Xs, Ys), clpfd:all_distinct(Ys).
terms([], []).
terms([X|Xs], [Y|Ys]) :- ( var(X) -> Y = X ; Y is X ), terms(Xs, Ys).
