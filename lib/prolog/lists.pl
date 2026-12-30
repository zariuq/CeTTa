:- module(lists, [member/2, memberchk/2, append/3, append/2, prefix/2, reverse/2, flatten/2,
                  last/2, nextto/3, proper_length/2, same_length/2, clumped/2,
                  select/3, selectchk/3, select/4, selectchk/4, delete/3, subseq/3, permutation/2,
                  nth0/3, nth0/4, nth1/3, nth1/4, numlist/3,
                  is_set/1, list_to_set/2, subset/2, union/3, intersection/3, subtract/3,
                  sum_list/2, min_list/2, max_list/2,
                  min_member/2, min_member/3, max_member/2, max_member/3]).
:- autoload(library(error)).
:- meta_predicate min_member(2,-,+), max_member(2,-,+).

same_length([], []).
same_length([_|Xs], [_|Ys]) :- same_length(Xs, Ys).

% Carry the next alternative in the tail so the final proof is deterministic.
member(X, [H|T]) :- member_(T, X, H).
member_(_, X, X).
member_([H|T], X, _) :- member_(T, X, H).

% Each element commits to its first unifier in the second list.
intersection([], _, Zs) => Zs = [].
intersection([X|Xs], Ys, Zs) =>
    ( memberchk(X, Ys) -> Zs = [X|Rest] ; Zs = Rest ),
    intersection(Xs, Ys, Rest).

subtract([], _, Zs) => Zs = [].
subtract([X|Xs], Ys, Zs) =>
    ( memberchk(X, Ys) -> Zs = Rest ; Zs = [X|Rest] ),
    subtract(Xs, Ys, Rest).

union([], Ys, Zs) => Zs = Ys.
union([X|Xs], Ys, Zs) =>
    ( memberchk(X, Ys) -> Zs = Rest ; Zs = [X|Rest] ),
    union(Xs, Ys, Rest).

subset([], _) => true.
subset([X|Xs], Ys) => memberchk(X, Ys), subset(Xs, Ys).

is_set(Xs) :- is_list(Xs), length(Xs, N), sort(Xs, Ys), length(Ys, N).

numlist(Lo, Hi, List) :-
    must_be(integer, Lo), must_be(integer, Hi), Lo =< Hi, numbers(Lo, Hi, List).
numbers(Lo, Hi, [Lo|Rest]) :-
    ( Lo == Hi -> Rest = [] ; Next is Lo+1, numbers(Next, Hi, Rest) ).

append([], Ys, Ys).
append([X|Xs], Ys, [X|Zs]) :- append(Xs, Ys, Zs).

append(Lists, All) :- must_be(list, Lists), join(Lists, All).
join([], []).
join([Xs|Rest], All) :- append(Xs, Tail, All), join(Rest, Tail).

prefix([], _).
prefix([X|Xs], [X|Ys]) :- prefix(Xs, Ys).

% Either bound spine limits the length of the other. When the input
% is ground and the result is fresh, the input supplies both bounds.
% An attributed result must see the ordinary sequence of bindings.
reverse(Xs, Ys) :-
    ( var(Ys), ground(Xs), \+attvar(Ys) -> rev(Xs, [], Ys, Xs)
    ; rev(Xs, [], Ys, Ys) ).
rev([], Acc, Acc, []).
rev([X|Xs], Acc, Ys, [_|Rest]) :- rev(Xs, [X|Acc], Ys, Rest).

flatten(Term, List) :- flatten(Term, Result, []), List = Result.
flatten(X, [X|Tail], Tail) :- var(X), !.
flatten([], Tail, Tail) :- !.
flatten([X|Xs], Out, Tail) :- !,
    flatten(X, Out, Next), flatten(Xs, Next, Tail).
flatten(X, [X|Tail], Tail).

last([H|T], X) :- last_tail(T, H, X).
last_tail([], X, X).
last_tail([H|T], _, X) :- last_tail(T, H, X).

nextto(X, Y, [A|As]) :- neighbours(As, A, X, Y).
neighbours([B|_], X, X, B).
neighbours([B|Bs], _, X, Y) :- neighbours(Bs, B, X, Y).

proper_length(Xs, N) :- is_list(Xs), length(Xs, L), N = L.

% Runs of identical elements, each with its length.
clumped([], []).
clumped([X|Xs], [X-N|Rest]) :- run(Xs, X, 1, N, Ys), clumped(Ys, Rest).
run([Y|Ys], X, M, N, Rest) :- X == Y, !, K is M+1, run(Ys, X, K, N, Rest).
run(Ys, _, N, N, Ys).

select(X, [H|T], Rest) :- remove_one(T, H, X, Rest).
remove_one(T, X, X, T).
remove_one([Y|Ys], H, X, [H|Tail]) :- remove_one(Ys, Y, X, Tail).

selectchk(X, Xs, Rest) :- select(X, Xs, Ys), !, Rest = Ys.

% Two lists that differ in at most one place, where one has X and the other Y.
select(X, Xs, Y, Ys) :- replace_one(Xs, X, Y, Ys).
replace_one([X|Zs], X, Y, [Y|Zs]).
replace_one([Z|Xs], X, Y, [Z|Ys]) :- replace_one(Xs, X, Y, Ys).
selectchk(X, Xs, Y, Ys) :- select(X, Xs, Y, Ys), !.

delete([], _, []).
delete([X|Xs], Y, Rest) :-
    ( X \= Y -> Rest = [X|More] ; Rest = More ),
    delete(Xs, Y, More).

subseq(Xs, Ys, Rest) :-
    ( is_list(Xs) -> true
    ; is_list(Ys), is_list(Rest) -> true
    ; partial(Xs), partial(Ys), partial(Rest), instantiation_error(Xs) ),
    chosen(Xs, Ys, Rest).
partial(Xs) :- ( is_list_or_partial_list(Xs) -> true ; type_error(list, Xs) ).
chosen([], [], []).
chosen([X|Xs], Ys, [X|Rest]) :- chosen(Xs, Ys, Rest).
chosen([X|Xs], [X|Ys], Rest) :- chosen(Xs, Ys, Rest).

% The length of either list bounds the search.
permutation(Xs, Ys) :-
    ( is_list_or_partial_list(Xs), is_list_or_partial_list(Ys) -> same_length(Xs, Ys)
    ; must_be(list, Xs), must_be(list, Ys) ),
    permuted(Xs, Ys).
permuted([], []).
permuted(Xs, [Y|Ys]) :- select(Y, Xs, Rest), permuted(Rest, Ys).

nth0(I, List, X) :- indexed(I, 0, List, X).
nth0(I, List, X, Rest) :- ( var(I) -> true ; must_be(nonneg, I) ), indexed(I, 0, List, X, Rest).
nth1(I, List, X) :- indexed(I, 1, List, X).
nth1(I, List, X, Rest) :- ( var(I) -> true ; must_be(positive_integer, I) ), indexed(I, 1, List, X, Rest).

% Only the four-argument relation observes the list with one item
% removed. An ordinary selection can release each prefix as it goes.
indexed(I, Base, List, X) :-
    ( var(I) -> index_from(List, Base, I, X)
    ; ( integer(I) -> true ; must_be(integer, I) ), I >= Base, N is I-Base,
      ( N < 1<<63 -> true ; representation_error(int64_t(N)) ),
      at_offset(N, List, X) ).

at_offset(0, List, X) :- !, List = [X|_].
at_offset(N, [_|Ys], X) :- M is N-1, at_offset(M, Ys, X).

index_from([X|_], I, I, X).
index_from([_|Ys], N, I, X) :- M is N+1, index_from(Ys, M, I, X).

indexed(I, Base, List, X, Rest) :-
    ( var(I) -> index_from(List, Base, I, X, Rest)
    ; must_be(integer, I), I >= Base, N is I-Base,
      at_offset(N, List, X, Rest) ).

at_offset(0, List, X, Rest) :- !, List = [X|Rest].
at_offset(N, [Y|Ys], X, [Y|Rest]) :- M is N-1, at_offset(M, Ys, X, Rest).

index_from([X|Rest], I, I, X, Rest).
index_from([Y|Ys], N, I, X, [Y|Rest]) :-
    M is N+1, index_from(Ys, M, I, X, Rest).

% Stable keysort puts the first occurrence of each term first. Restore
% the input order by position without copying open elements.
list_to_set(List, Set) :-
    ( is_list(List) -> true ; length(List, _), throw(error(instantiation_error,_)) ),
    positions(List, 0, Indexed),
    keysort(Indexed, ByKey),
    first_positions(ByKey, First),
    keysort(First, ByPosition),
    values(ByPosition, Set).

positions([], _, []).
positions([K|Ks], I, [K-I|Ps]) :- J is I+1, positions(Ks, J, Ps).

first_positions([], []).
first_positions([K-I|Pairs], [I-K|Rest]) :-
    skip_equal(Pairs, K, More), first_positions(More, Rest).

skip_equal([V-_|Pairs], K, More) :- V == K, !, skip_equal(Pairs, K, More).
skip_equal(Pairs, _, Pairs).

values([], []).
values([_-V|Ps], [V|Vs]) :- values(Ps, Vs).

% What follows the elements of a list that does not end in [] goes to the predicate itself, which has
% no rule for it.
sum_list([], Sum) => Sum = 0.
sum_list([X|Xs], Sum) => A is 0+X, total(Xs, A, Sum).
total(Xs, A, Sum) :-
    (   nonvar(Xs), Xs = [X|Ys] -> B is A+X, total(Ys, B, Sum)
    ;   Xs == [] -> Sum = A
    ;   sum_list(Xs, Sum) ).

min_list([], _) => fail.
min_list([X|Xs], Min) => least(Xs, X, Min).
least(Xs, A, Min) :-
    (   nonvar(Xs), Xs = [X|Ys] -> B is min(X,A), least(Ys, B, Min)
    ;   Xs == [] -> Min = A
    ;   min_list(Xs, Min) ).
max_list([], _) => fail.
max_list([X|Xs], Max) => greatest(Xs, X, Max).
greatest(Xs, A, Max) :-
    (   nonvar(Xs), Xs = [X|Ys] -> B is max(X,A), greatest(Ys, B, Max)
    ;   Xs == [] -> Max = A
    ;   max_list(Xs, Max) ).

% The first element that comes before, or after, all others in the order.
min_member(_, []) => fail.
min_member(Min, [X|Xs]) => first_of(Xs, X, Min).
first_of([], X, Min) => Min = X.
first_of([Y|Ys], X, Min) => ( X @=< Y -> first_of(Ys, X, Min) ; first_of(Ys, Y, Min) ).
first_of(Rest, _, Min) => min_member(Min, Rest).
max_member(_, []) => fail.
max_member(Max, [X|Xs]) => last_of(Xs, X, Max).
last_of([], X, Max) => Max = X.
last_of([Y|Ys], X, Max) => ( Y @=< X -> last_of(Ys, X, Max) ; last_of(Ys, Y, Max) ).
last_of(Rest, _, Max) => max_member(Max, Rest).

min_member(_, _, []) => fail.
min_member(Order, Min, [X|Xs]) => first_by(Xs, Order, X, Min).
first_by([], _, X, Min) => Min = X.
first_by([Y|Ys], Order, X, Min) =>
    ( call(Order, X, Y) -> first_by(Ys, Order, X, Min) ; first_by(Ys, Order, Y, Min) ).
first_by(Rest, Order, _, Min) => min_member(Order, Min, Rest).
max_member(_, _, []) => fail.
max_member(Order, Max, [X|Xs]) => last_by(Xs, Order, X, Max).
last_by([], _, X, Max) => Max = X.
last_by([Y|Ys], Order, X, Max) =>
    ( call(Order, Y, X) -> last_by(Ys, Order, X, Max) ; last_by(Ys, Order, Y, Max) ).
last_by(Rest, Order, _, Max) => max_member(Order, Max, Rest).
