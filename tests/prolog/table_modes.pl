% Tables with moded arguments. All answers for the same inputs are joined into one, each
% output by its own mode. A mode names a predicate or one of min, max, first, last and sum.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(prolog_wrap)).
:- dynamic law/3.
:- discontiguous law/3.

:- dynamic score/2, item/3.
score(1, 3). score(1, 1). score(2, 5). score(1, 2). score(2, 5).
item(1, 3, a). item(1, 1, b). item(2, 5, c). item(1, 2, d).

:- table lowest(_, min), highest(_, max), earliest(_, first), earliest2(_, -), latest(_, last), total(_, sum),
         both(_, min, max), ends(_, first, last), mixed(_, sum, lattice(joined/3)), all(sum, max), plain(index, +, min),
         by_key(min, _, _), longest(_, lattice(longer/3)), longest2(_, lattice(longer)), longest3(_, lattice(longer(_, _, _))),
         greatest(_, po((>)/2)), least(_, po(<)), greatest2(_, po(user:better/2)).
lowest(K, V) :- score(K, V).
highest(K, V) :- score(K, V).
earliest(K, V) :- score(K, V).
earliest2(K, V) :- score(K, V).
latest(K, V) :- score(K, V).
total(K, V) :- score(K, V).
both(K, V, W) :- item(K, V, W).
ends(K, V, W) :- item(K, V, W).
mixed(K, V, W) :- item(K, V, W).
all(V, W) :- item(_, V, W).
plain(K, W, V) :- item(K, V, W).
by_key(V, K, W) :- item(K, V, W).
longest(1, X) :- member(X, [ab, a, abc, b, xyz]).
longest2(1, X) :- member(X, [ab, a, abc, b, xyz]).
longest3(1, X) :- member(X, [ab, a, abc, b, xyz]).
greatest(K, V) :- score(K, V).
least(K, V) :- score(K, V).
greatest2(K, V) :- score(K, V).
joined(X, Y, Z) :- atom_concat(X, Y, Z).
longer(X, Y, Z) :- atom_length(X, A), atom_length(Y, B), ( A >= B -> Z = X ; Z = Y ).
better(X, Y) :- X > Y.

answers(Goal, L) :- findall(Goal, Goal, L0), sort(L0, L).
law(answers(lowest(_, _), L), L, [[lowest(1, 1), lowest(2, 5)]]).
law(answers(highest(_, _), L), L, [[highest(1, 3), highest(2, 5)]]).
law(answers(earliest(_, _), L), L, [[earliest(1, 3), earliest(2, 5)]]).
law(answers(earliest2(_, _), L), L, [[earliest2(1, 3), earliest2(2, 5)]]).
law(answers(latest(_, _), L), L, [[latest(1, 2), latest(2, 5)]]).
law(answers(total(_, _), L), L, [[total(1, 6), total(2, 10)]]).
law(answers(total(1, _), L), L, [[total(1, 6)]]).
law(answers(both(_, _, _), L), L, [[both(1, 1, d), both(2, 5, c)]]).
law(answers(ends(_, _, _), L), L, [[ends(1, 3, d), ends(2, 5, c)]]).
law(answers(mixed(_, _, _), L), L, [[mixed(1, 6, abd), mixed(2, 5, c)]]).
law(answers(all(_, _), L), L, [[all(11, d)]]).
law(answers(plain(_, _, _), L), L, [[plain(1, a, 3), plain(1, b, 1), plain(1, d, 2), plain(2, c, 5)]]).
law(answers(by_key(_, _, _), L), L, [[by_key(1, 1, b), by_key(2, 1, d), by_key(3, 1, a), by_key(5, 2, c)]]).
law(answers(longest(_, _), L), L, [[longest(1, abc)]]).
law(answers(longest2(_, _), L), L, [[longest2(1, abc)]]).
law(answers(longest3(_, _), L), L, [[longest3(1, abc)]]).
law(answers(greatest(_, _), L), L, [[greatest(1, 3), greatest(2, 5)]]).
law(answers(greatest2(_, _), L), L, [[greatest2(1, 3), greatest2(2, 5)]]).
law(answers(least(_, _), L), L, [[least(1, 1), least(2, 5)]]).

% A route and its length through a graph with cycles.
edge(a, b, 4). edge(b, c, 1). edge(a, c, 7). edge(c, a, 1). edge(c, d, 2). edge(b, d, 5).
:- table route(_, _, lattice(cheaper/3)), hops(_, _, min, max), distance(_, _, min), ways(_, sum), nearest(_, po(nearer/2)).
route(X, Y, r(C, [X,Y])) :- edge(X, Y, C).
route(X, Y, r(C, P)) :- route(X, Z, R), R = r(C0, P0), edge(Z, Y, C1), C is C0+C1, append(P0, [Y], P).
cheaper(r(C1, P1), r(C2, P2), R) :- ( C2 < C1 -> R = r(C2, P2) ; R = r(C1, P1) ).
distance(X, Y, C) :- edge(X, Y, C).
distance(X, Y, C) :- distance(X, Z, C0), edge(Z, Y, C1), C is C0+C1.
hops(X, Y, 1, C) :- edge(X, Y, C).
hops(X, Y, N, C) :- N0 is 1, edge(X, Z, C), edge(Z, Y, _), N is N0+1.
nearest(X, Y-C) :- edge(X, Y, C).
nearest(X, Y-C) :- nearest(X, R), R = Z-C0, edge(Z, Y, C1), C is C0+C1, C < 20.
nearer(_-C1, _-C2) :- C1 < C2.
law(answers(route(a, _, _), L), L,
    [[route(a, a, r(6, [a,b,c,a])), route(a, b, r(4, [a,b])), route(a, c, r(5, [a,b,c])), route(a, d, r(7, [a,b,c,d]))]]).
law(( answers(distance(_, _, _), L), length(L, N) ), N, [12]).
law(answers(hops(a, _, _, _), L), L, [[hops(a, a, 2, 7), hops(a, b, 1, 4), hops(a, c, 1, 7), hops(a, d, 2, 7)]]).
law(answers(nearest(a, _), L), L, [[nearest(a, b-4)]]).

% Every way through a graph without cycles counts once.
step(s, a). step(s, b). step(a, c). step(b, c). step(c, d). step(c, e). step(d, t). step(e, t).
ways(t, 1).
ways(X, N) :- step(X, Y), ways(Y, N).
law(answers(ways(_, _), L), L, [[ways(a, 2), ways(b, 2), ways(c, 2), ways(d, 1), ways(e, 1), ways(s, 4), ways(t, 1)]]).

% An output that is given would ask another question.
law(lowest(1, 3), -, raises(uninstantiation_error(3))).
law(both(1, 1, _), -, raises(uninstantiation_error(1))).
law(both(1, _, d), -, raises(uninstantiation_error(d))).

% declarations
declared(Spec, R) :- catch(( table(Spec), R = yes ), error(E, _), R = E).
law(( member(S, [d1(_, po(p/3)), d1(_, lattice(p/2)), d1(_, po(p(_, _))), d1(_, po(_)), d1(_, lattice(_)), d1(_, foo), 1]), declared(S, R) ), R,
    [domain_error(po_arity, 3), domain_error(lattice_arity, 2), type_error(atom, p(_, _)), instantiation_error, instantiation_error,
     domain_error(tabled_mode, foo), type_error(table_declaration, 1)]).
:- table zero.
zero :- member(_, [1, 2]).
law(findall(x, zero, L), L, [[x]]).
law(( predicate_property(both(_, _, _), tabled(T)) ), T, [variant]).
shown(Goal, Free, Key, Output) :-
    once(current_predicate_wrapper(Goal, table, _, (( Free -> true ; _ ), '$tabling':start_moded_tabling(_, _, _, _:Key, Output)))).
law(shown(both(A, B, C), F, K, O), [A,B,C]-F-K-O, [[A1,B1,C1]-(var(B1), var(C1))-'$both$2'(A1)-s(B1, C1)]).
law(shown(total(A, B), F, K, O), [A,B]-F-K-O, [[A1,B1]-var(B1)-'$total$1'(A1)-B1]).
law(shown(all(A, B), _, K, O), [A,B]-K-O, [[A1,B1]-'$all$2'-s(A1, B1)]).

% New facts give new answers once the tables are gone.
law(( answers(both(1, _, _), _), assertz(item(1, 0, z)), abolish_all_tables, answers(both(1, _, _), L), retract(item(1, 0, z)), abolish_all_tables ), L,
    [[both(1, 0, z)]]).

:- initialization(( check_laws(table_modes), halt )).
