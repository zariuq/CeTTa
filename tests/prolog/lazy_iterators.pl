% Predicates that lazy_list_iterator/4 declares: one step gives several elements of a list.
:- use_module(laws).
:- use_module(library(lazy_lists)).
:- discontiguous law/3.

:- lazy_list_iterator(terms(Stream), T, read(Stream, T), T == end_of_file).
:- lazy_list_iterator(numbers, N, next(N), N == 5).
:- lazy_list_iterator(other:numbers(Last), N, user:next(N), N > Last).

:- dynamic at/1.
at(0).
next(N) :- retract(at(N0)), N is N0+1, assertz(at(N)).
from(N, Goal) :- retractall(at(_)), assertz(at(N)), call(Goal).

law(( open_string("a. b. c. ", S), lazy_list(terms(S, 2), L), lazy_list_length(L, N) ), L-N, [[a, b, c]-3]).
law(( open_string("a. b. c. ", S), lazy_list(terms(S, 1), L), L = [X|_], read(S, Y) ), X-Y, [a-b]).
law((from(0, lazy_list(numbers(3), L)), lazy_list_materialize(L)), L, [[1, 2, 3, 4]]).
law((from(0, lazy_list(other:numbers(9, 4), L)), lazy_list_materialize(L)), L, [[1, 2, 3, 4, 5, 6, 7, 8, 9]]).

% As many elements as are wanted, the end left open.
law(from(0, numbers(0, L, E)), L-E, [E1-E1]).
law(from(0, numbers(2, L, E)), L-E, [[1, 2|E1]-E1]).
law(from(4, numbers(7, L, E)), L-E, [[]-[]]).
law(numbers(-1, L, _), L, raises(domain_error(not_less_than_zero, -1))).
law(numbers(_, L, _), L, raises(instantiation_error)).

% A declaration and nothing else.
declared(Iterator) :- expand_term((:- lazy_list_iterator(Iterator, T, read(T), T == end_of_file)), _).
law(lazy_list_iterator(numbers, N, next(N), N == 5), x,
    raises(context_error(nodirective, lazy_list_iterator(numbers, N1, next(N1), N1 == 5)))).
law(declared(_), x, raises(instantiation_error)).
law(declared(1), x, raises(type_error(compound, 1))).

:- initialization(( check_laws(lazy_iterators), halt )).
