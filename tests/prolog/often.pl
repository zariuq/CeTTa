% What a goal gives each time it is called, and in which order things happen.
:- module(often, [often/3, order/2, noted/1]).
:- use_module(library(lists)).
:- meta_predicate often(?, 0, -), answer(?, 0, -), order(0, -).

% The answers of Goal, up to six, with the error that ends the search if there is one: once, then a
% hundred times, and then once more. If the last time differs from the first, that shows.
often(T, Goal, Answers) :-
    outcome(T, Goal, First), forall(between(1, 100, _), outcome(T, Goal, _)), outcome(T, Goal, Last),
    ( First =@= Last -> Answers = First ; Answers = first_then(First, Last) ).
outcome(T, Goal, Outcome) :-
    nb_setval(left, 6), findall(X, answer(T, Goal, X), Outcome).
answer(T, Goal, X) :-
    catch(Goal, error(E, _), true), ( var(E) -> X = T ; X = error(E) ),
    nb_getval(left, K), M is K-1, nb_setval(left, M), ( M =:= 0 -> ! ; true ).

% The answers of Goal and the cleanup after it, in their order. The cleanup of a goal that has no
% alternative left comes before its last answer.
order(Goal, Order) :-
    nb_setval(order, []), forall(call_cleanup(Goal, noted(cleanup)), noted(answer)),
    nb_getval(order, Latest), reverse(Latest, Order).
noted(X) :- nb_getval(order, L), nb_setval(order, [X|L]).
