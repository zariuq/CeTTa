% Whatever way a program runs, it gives the same answers: any small programs, made by chance, as
% random_programs.pl runs them.
%
% With two numbers after -- it takes the programs with these numbers and those between them. In
% SWI-Prolog 10.1.21 one of about 5,000 differs: a variable without a value that is given twice to the
% last call of a loaded clause arrives there as two.
:- use_module(laws).
:- use_module(random_programs).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- dynamic(d/1).

prepared :- retractall(d(_)), forall(member(X, [a, 1, f(b)]), assertz(d(X))).

constant(X) :-
    one_of([a, a, a, b, c, 1, 1, 1, 2, 3, 0, -1, 1.0, "a", [], '[]', 'X y', 1180591620717411303424], X).

term(Vs, D, T) :-
    below(10, K),
    (   K < 5 -> one_of(Vs, T)
    ;   ( K < 8 ; D =:= 0 ) -> constant(T)
    ;   E is D-1, maplist(term(Vs, E), [A, B, C]), one_of([[]|Vs], V),
        one_of([f(A), A-B, [A|V], [A, B], g(A, B, C)], T)
    ).

goal(Vs, D, G) :-
    below(2, K),
    (   ( K =:= 0 ; D =:= 0 ) -> nb_getval(kinds, Ks), one_of(Ks, Kind), simple(Kind, Vs, G)
    ;   E is D-1, nested(Vs, E, G)
    ).

simple(call, Vs, G) :- !, call_of(Vs, G).
simple(Kind, Vs, G) :-
    one_of(Vs, A), one_of(Vs, B), term(Vs, 2, T), kind(Kind, A, B, T, Gs), one_of(Gs, G0),
    ( G0 = (X = Y), X == Y -> G = true ; G = G0 ).

% The goals of each kind, for two variables and a term.
kind(cut, _, _, _, [!]).
kind(equal, A, B, T, [A = T, A = B, A = T]).
kind(mark, A, _, T, [m(A), m(A), m(T)]).
kind(same, A, _, T, [A == T, A \== T, A \= T]).
kind(type, A, _, _, [var(A), nonvar(A), atom(A), integer(A), number(A), atomic(A), compound(A)]).
kind(number, A, B, T, [A is 1, A is B, A is B+1, A is B-1, A is A+B, A is B*2, A is B//A, A is T,
                       A is max(A, B), succ(A, B), succ(B, A)]).
kind(compare, A, B, _, [A > 0, A < 2, A =:= 1, A =< B, A =\= B]).
kind(term, A, B, T, [functor(T, A, _), arg(1, T, A), T =.. [A|_], copy_term(T, A), length(A, 2),
                     (A = 1, length(B, A)), atom_length(T, A)]).
kind(global, A, _, T, [b_setval(global, T), b_getval(global, A)]).
kind(wait, A, B, T, [freeze(A, m(B)), freeze(A, B = T), dif(A, T), frozen(A, _)]).
kind(facts, A, _, T, [d(A), d(T), assertz(user:d(T)), asserta(user:d(T)), retract(user:d(T))]).
kind(choice, A, B, T, [between(1, 3, A), member(A, [a, 1, T]), member(A, [2, T]), append(A, B, [T, 2]),
                       select(A, [a, T, 1], B), nth0(A, [a, T, 1], B), sub_atom(abc, A, 1, _, B),
                       atom_concat(A, B, ab)]).
kind(end, _, _, T, [fail, true, throw(T), throw(ball)]).

% A call of a predicate that stands before the one that is being made, or a turn with any of them.
call_of(Vs, G) :-
    below(4, K),
    (   K =:= 0 -> nb_getval(all, Ps), a_call(Ps, Vs, A), G = turn(A)
    ;   nb_getval(before, Ps), a_call(Ps, Vs, A), G = (turn, A)
    ).
a_call([], Vs, m(A)) :- one_of(Vs, A).
a_call([P|Ps], Vs, G) :-
    one_of([P|Ps], Q/N), length(As, N), maplist(term(Vs, 1), As), started(Q, As, Bs), G =.. [Q|Bs].

% The first argument of a loop: how often it goes round, or the list it walks through.
started(c_1, [_|As], [N|As]) :- !, below(5, N).
started(w_1, [A|As], [Xs|As]) :- !, one_of([[], [A], [a, 1, b], [A, 2], [1, 2, 3, f(A)]], Xs).
started(_, As, As).

nested(Vs, D, G) :-
    maplist(goal(Vs, D), [A, B, C]), term(Vs, 1, T), one_of(Vs, V), one_of(Vs, W),
    folds(A, V, W, Fs), closures(Vs, T, V, Cs),
    append([[(A, B), (A ; B), (A ; B), (A -> B ; C), (A -> B ; C), (A *-> B ; C), (A -> B), (A *-> B),
             \+ A, call(A), once(A), ignore(A), forall(A, B), findall(T, A, V), (A, !, B), (X = A, X),
             catch(A, _, B), catch(A, ball, B), catch(A, error(V, _), B), catch(A, f(V), B),
             catch(A, E, (B, throw(E)))], Fs, Cs], Gs),
    one_of(Gs, G).

folds(A, V, W, Fs) :-
    (   nb_getval(with_folds, yes)
    ->  Fs = [aggregate_all(count, A, V), aggregate_all(sum(W), A, V), aggregate_all(sum(1), A, V),
              (aggregate_all(max(X), (A, X = W), Y), V = Y)]
    ;   Fs = []
    ).

% A goal without its last argument, called with one.
closures(Vs, T, V, Cs) :-
    (   nb_getval(kinds, Ks), memberchk(call, Ks)
    ->  nb_getval(before, Ps), a_call(Ps, Vs, A), A =.. As, append(Bs, [_], As), C =.. Bs,
        Cs = [(turn, call(C, T)), (turn, call(C, V)), (turn, maplist(C, [T, a])), maplist(C, [])]
    ;   Cs = []
    ).

% The clauses of one predicate: a table, a loop that counts down, a loop that walks through a list, or
% any clauses. A loop that takes no turns has only goals with few answers, or it would be too long.
clauses(P/N, Cs) :-
    Few = [cut, equal, mark, mark, same, type, number, compare, term, global, wait],
    below(2, K),
    (   K =:= 0, memberchk(P, [c_1, w_1]) -> Ks = Few, Turn = []
    ;   append(Few, [equal, facts, choice, end, call, call, call], Ks), Turn = [turn]
    ),
    nb_setval(kinds, Ks), clauses(P, N, Turn, Cs).

clauses(f_1, _, _, Cs) :- !, some(3, 16, fact, Cs).
clauses(c_1, _, Turn, Cs) :- !,
    Vs = [N, A, B, C], some(0, 2, goal(Vs, 1), Gs0), some(0, 1, goal(Vs, 1), Gs1),
    term(Vs, 1, T), one_of([A, [N|A], T], U), one_of([B, C], W),
    append([[N > 0|Gs0], [M is N-1|Gs1], Turn, [c_1(M, U, W)]], Gs), joined(Gs, Body),
    maplist(head([X, _]), [H1, H2]),
    one_of([(c_1(0, H1, H2) :- true), (c_1(0, H1, H2) :- !), (c_1(V, X, X) :- V =:= 0, !),
            (c_1(0, X, X) :- m(X))], Base),
    Step = (c_1(N, A, B) :- Body),
    one_of([[Base, Step], [Step, Base]], Cs).
clauses(w_1, _, Turn, Cs) :- !,
    Vs = [E, A, B, C], some(0, 3, goal(Vs, 1), Gs0),
    term(Vs, 1, T), one_of([A, [E|A], T], U), one_of([B, C], W),
    append([Gs0, Turn, [w_1(Es, U, W)]], Gs), joined(Gs, Body),
    head(Vs, H), one_of([E, E, E, H], F), maplist(head([X, _]), [H1, H2]),
    one_of([(w_1([], H1, H2) :- true), (w_1([], X, X) :- true), (w_1([], X, X) :- !)], Base),
    Step = (w_1([F|Es], A, B) :- Body),
    one_of([[Base, Step], [Step, Base], [Base, Step, (w_1([_|Rs], P, Q) :- w_1(Rs, P, Q))]], Cs).
clauses(P, N, _, Cs) :- some(1, 4, a_clause(P, N), Cs).

fact((f_1(A, B) :- true)) :- maplist(constant, [A, C]), one_of([_, f(A), C, C], B).

a_clause(P, N, (H :- B)) :-
    length(Vs, 3), length(As, N), maplist(head(Vs), As), H =.. [P|As],
    some(0, 3, goal(Vs, 2), Gs), joined(Gs, B).
head(Vs, A) :- below(10, K), ( K < 6 -> one_of(Vs, A) ; K < 8 -> constant(A) ; term(Vs, 2, A) ).

program(Seed, Clauses, Goals) :-
    chance(Seed),
    findall(P/N, ( member(P, [p_1, p_2, p_3, p_4]), below(3, N0), N is N0+1 ), [P1, P2, P3, P4]),
    Ps = [f_1/2, P1, c_1/3, P2, w_1/3, P3, P4],
    nb_setval(all, Ps), nb_setval(before, []),
    findall(C, ( member(P, Ps), clauses(P, Cs), nb_getval(before, Bs), nb_setval(before, [P|Bs]),
                 member(C, Cs) ), Clauses),
    findall(G, ( member(P/N, Ps), between(1, 2, _), length(As, N), maplist(argument, As),
                 started(P, As, Bs), G =.. [P|Bs] ), Goals).
argument(A) :- below(3, K), ( K =:= 0 -> true ; term([_, _], 1, A) ).

differing(Folds, From, To, Seed, Goal, Texts) :-
    nb_setval(with_folds, Folds),
    numbers(From, To, A, B), between(A, B, Seed),
    program(Seed, Clauses, Goals), atomic_list_concat([Folds, Seed], '_', Name),
    different(unlimited, Name, Clauses, Goals, Goal, Texts).

% Folds that keep their value in a term come last, for they change how a program is run.
law(differing(no, 201, 280, Seed, Goal, Texts), Seed-Goal-Texts, []).
law(differing(yes, 201, 280, Seed, Goal, Texts), Seed-Goal-Texts, []).

:- initialization(( check_laws(random_clauses), halt )).
