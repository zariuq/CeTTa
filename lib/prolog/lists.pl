:- module(lists, [member/2, memberchk/2, append/3, append/2, reverse/2, flatten/2, last/2, select/3,
                  list_to_set/2, sum_list/2, min_list/2, max_list/2, nth0/3, nth0/4, nth1/3, nth1/4]).

% Carry the next alternative in the tail so the final proof is deterministic.
member(X, [H|T]) :- member_tail(T, X, H).
member_tail(_, X, X).
member_tail([H|T], X, _) :- member_tail(T, X, H).
memberchk(X, Xs) :- member(X, Xs), !.

append([], Ys, Ys).
append([X|Xs], Ys, [X|Zs]) :- append(Xs, Ys, Zs).

append([], []).
append([Xs|Rest], All) :- append(Xs, Tail, All), append(Rest, Tail).

% Either bound spine limits the length of the other.
reverse(Xs, Ys) :- rev(Xs, [], Ys, Ys).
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

select(X, [H|T], Rest) :- remove_one(T, H, X, Rest).
remove_one(T, X, X, T).
remove_one([Y|Ys], H, X, [H|Tail]) :- remove_one(Ys, Y, X, Tail).

nth0(I, List, X) :- indexed(I, 0, List, X, _).
nth0(I, List, X, Rest) :- indexed(I, 0, List, X, Rest).
nth1(I, List, X) :- indexed(I, 1, List, X, _).
nth1(I, List, X, Rest) :- indexed(I, 1, List, X, Rest).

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

sum_list(Xs, Sum) :- total(Xs, 0, Sum).
total([], S, S).
total([X|Xs], S, Sum) :- A is S+X, total(Xs, A, Sum).

min_list([H|T], Min) :- extreme(T, <, H, Min).
max_list([H|T], Max) :- extreme(T, >, H, Max).
extreme([], _, A, A).
extreme([X|Xs], Order, A, Result) :-
    ( call(Order,X,A) -> Next=X ; Next=A ),
    extreme(Xs, Order, Next, Result).
