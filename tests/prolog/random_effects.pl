% An effect that chooses a value: its handler goes on with 1 and then with 2. A goal made by chance has the
% same answers in the same order, and leaves the same notes on the way, as with member(X, [1, 2]) in the place
% of the effect: through conditions, negations, disjunctions, handlers of errors and collections of memory.
% A second handler goes on with 1, and with 2 only if the rest fails then. With it a goal has the first answer.
% Two kinds of goals are not made, since their meaning is another one: a cut of a clause is local after
% shift/1, and what is thrown in one branch of a handler doesn't end the others.
%
% With two numbers after -- it takes the goals with these numbers and those between them.
:- use_module(laws).
:- use_module(random_programs).
:- use_module(library(lists)).

choose(X) :- nb_getval(way, Way), ( Way == effect -> shift(op(X)) ; member(X, [1, 2]) ).
handled(G) :- reset(G, op(X), C), ( C == 0 -> true ; member(X, [1, 2]), churn, handled(C) ).
tried(G) :- reset(G, op(X), C), ( C == 0 -> true ; once(( member(X, [1, 2]), churn, tried(C) )) ).
note(X) :- nb_getval(notes, L), nb_setval(notes, [X|L]).
% Memory is used and given back.
churn :- ( member(_, [1, 2]), length(L, 30), L = [f(0, "t")|_], fail ; true ).
changes(C) :- arg(1, C, N0), N is N0+1, nb_setarg(1, C, N).

value(Vs, V) :- ( Vs = [_|_], below(5, K), K < 4 -> one_of(Vs, V) ; one_of([1, 2, 3], V) ).
goal(D, Vs0, Vs, G) :-
    below(100, K),
    (   ( D =:= 0 ; K < 30 ) -> value(Vs0, A), value(Vs0, B),
        one_of([choose(X)-[X|Vs0], choose(X)-[X|Vs0], choose(X)-[X|Vs0], choose(X)-[X|Vs0], member(X, [1, 2, 3])-[X|Vs0],
                (A \== B)-Vs0, (A \== B)-Vs0, note(A)-Vs0, note(A)-Vs0, churn-Vs0, garbage_collect-Vs0, true-Vs0], G-Vs)
    ;   D1 is D-1, goal(D1, Vs0, Vs1, A), goal(D1, Vs1, Vs2, B), goal(D1, Vs0, _, C),
        (   K < 45 -> Vs = Vs2, G = (A, B)
        ;   Vs = Vs0,
            one_of([(A -> B ; C), (A -> B ; C), (A -> B), (A *-> B ; C), \+ A, (true, A ; C), once(A), catch(A, b(_), note(9)),
                    catch(( churn, throw(b(1)) ), b(_), C), (\+ A -> B0 ; C)], G), ( var(B0) -> B0 = note(8) ; true )
        )
    ).

answers(Way, G, N-Notes) :-
    nb_setval(way, Way), nb_setval(notes, []), nb_setval(count, 0),
    forall(G, ( nb_getval(count, N0), N1 is N0+1, nb_setval(count, N1), note(end) )),
    nb_getval(count, N), nb_getval(notes, Notes).
differing(Seed, G, A, B) :-
    numbers(1, 1500, From, To), between(From, To, Seed), chance(Seed), D is 2 + Seed mod 3, goal(D, [], _, G),
    member(Handled-Plain, [handled(G)-G, once(tried(G))-once(G)]),
    answers(effect, Handled, A), answers(plain, Plain, B), A \== B.

% SWI-Prolog, whose continuations are frames, breaks what runs around them, and is not asked.
has_goals :- reset(( shift(a), _ > 0 ), a, C), C = call_continuation([_ > 0]).
law(differing(Seed, G, A, B), Seed-G-A-B, []) :- has_goals.

:- initialization(( check_laws(random_effects), halt )).
