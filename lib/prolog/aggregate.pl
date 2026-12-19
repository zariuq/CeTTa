:- module(aggregate, [foldall/4, aggregate_all/3]).
:- meta_predicate foldall(2, 0, ?, ?), aggregate_all(?, 0, ?).

% The accumulator is local to this invocation and survives each retry
% of the generator. No list of all generator answers is retained.
foldall(Folder, Generate, Initial, Value) :-
    State = result(Initial),
    ( call(Generate), arg(1, State, Old), once(call(Folder, Old, Next)),
      nb_setarg(1, State, Next), fail
    ; arg(1, State, Value) ).

aggregate_all(count, Goal, Total) :- foldall(increment, Goal, 0, Total).
aggregate_all(sum(Expr), Goal, Total) :- foldall(add(Expr), Goal, 0, Total).
aggregate_all(bag(X), Goal, Bag) :- findall(X, call(Goal), Bag).
aggregate_all(set(X), Goal, Set) :- findall(X, call(Goal), Bag), sort(Bag, Set).
increment(N, M) :- M is N+1.
add(E, N, M) :- M is N+E.
