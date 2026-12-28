% Random numbers and random choices. What is chosen varies, so a law says what holds for
% every one of many choices, or it leaves only one thing to choose.
:- use_module(laws).
:- use_module(library(random)).
:- discontiguous law/3.

always(Goal, Property) :- forall(between(1, 200, _), ( Goal, Property )).
answer(Goal, R) :- catch(( Goal -> R = Goal ; R = no ), error(R, _), true).
part([], _).
part([X|Xs], [Y|Ys]) :- ( X == Y -> part(Xs, Ys) ; part([X|Xs], Ys) ).

% Numbers.
law(always(random(X), ( float(X), X > 0.0, X < 1.0 )), x, [x]).
law(always(random_between(1, 6, X), ( integer(X), X >= 1, X =< 6 )), x, [x]).
law(always(random_between(-5, 100000000000000000000000, X),
    ( integer(X), X >= -5, X =< 100000000000000000000000 )), x, [x]).
law(always(random(1, 6, X), ( integer(X), X >= 1, X < 6 )), x, [x]).
law(always(random(1.0, 6, X), ( float(X), X >= 1.0, X < 6.0 )), x, [x]).
law(always(random(1, 2.5, X), ( float(X), X >= 1.0, X < 2.5 )), x, [x]).
law(always(random(2.0, 1.0, X), ( float(X), X > 1.0, X =< 2.0 )), x, [x]).
law(always(X is random(10), ( integer(X), X >= 0, X < 10 )), x, [x]).
law(always(X is random_float, ( float(X), X > 0.0, X < 1.0 )), x, [x]).
law((X is random(100000000000000000000000), integer(X), X < 100000000000000000000000), x, [x]).
% All of a few numbers appear sooner or later.
law((findall(X, ( between(1, 500, _), random_between(1, 4, X) ), L), sort(L, S)), S, [[1, 2, 3, 4]]).
law((findall(X, ( between(1, 500, _), random(1, 4, X) ), L), sort(L, S)), S, [[1, 2, 3]]).
law((findall(X, ( between(1, 500, _), random_member(X, [a, b, c]) ), L), sort(L, S)), S, [[a, b, c]]).
law((findall(P, ( between(1, 1000, _), random_permutation([a, b, c], P) ), L), sort(L, S)), S,
    [[[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]]).
law((member(G, [random_between(3, 3, _), random_between(2, 1, _), random_between(a, 1, _),
     random_between(_, 1, _), random_between(1, _, _), random_between(1, 2.0, _),
     random_between(1, 2, 7), random_between(1, 1, 1), random(1, 1, _), random(2, 1, _),
     random(a, 1, _), random(_, 1, _), random(1, 5, a), random(1.0, 1.0, _)]), answer(G, R)), G-R,
    [random_between(3, 3, 3)-random_between(3, 3, 3), random_between(2, 1, _)-no,
     random_between(a, 1, _)-type_error(integer, a), random_between(_, 1, _)-instantiation_error,
     random_between(1, _, _)-instantiation_error, random_between(1, 2.0, _)-type_error(integer, 2.0),
     random_between(1, 2, 7)-no, random_between(1, 1, 1)-random_between(1, 1, 1),
     random(1, 1, _)-domain_error(not_less_than_one, 0),
     random(2, 1, _)-domain_error(not_less_than_one, -1), random(a, 1, _)-type_error(number, a),
     random(_, 1, _)-instantiation_error, random(1, 5, a)-no,
     random(1.0, 1.0, 1.0)-random(1.0, 1.0, 1.0)]).

% Members, permutations, sets and sequences.
law(always(random_member(X, [a, b, c]), memberchk(X, [a, b, c])), x, [x]).
law(always(random_select(X, [a, b, c], R), msort([X|R], [a, b, c])), x, [x]).
law(always(random_select(x, L, [a, b]), ( length(L, 3), msort(L, [a, b, x]) )), x, [x]).
law(always(random_permutation([1, 2, 3, 4], P), msort(P, [1, 2, 3, 4])), x, [x]).
law(always(random_permutation(P, [1, 2, 3]), msort(P, [1, 2, 3])), x, [x]).
law(always(random_permutation([1, 2], [X|Xs]), msort([X|Xs], [1, 2])), x, [x]).
law(always(random_perm2(a, b, X, Y), msort([X, Y], [a, b])), x, [x]).
law(always(randset(3, 10, S), ( length(S, 3), sort(S, S),
    forall(member(E, S), ( integer(E), E >= 1, E =< 10 )) )), x, [x]).
law(always(randseq(5, 9, S), ( sort(S, T), length(T, 5),
    forall(member(E, S), ( integer(E), E >= 1, E =< 9 )) )), x, [x]).
law(always(random_subseq([a, b, c, d], S, R), ( append(S, R, L), msort(L, [a, b, c, d]),
    part(S, [a, b, c, d]), part(R, [a, b, c, d]) )), x, [x]).
law(always(random_numlist(0.5, 1, 10, L), ( is_list(L), sort(L, L),
    forall(member(E, L), ( E >= 1, E =< 10 )) )), x, [x]).
law((numlist(1, 5000, L), random_permutation(L, P), P \== L, msort(P, L), randset(5000, 5000, S),
     S == L), x, [x]).
law((member(G, [random_member(_, []), random_member(_, _), random_member(_, foo),
     random_member(_, [a|_]), random_member(z, [a, b]), random_member(X, [X]), random_select(_, [], _),
     random_select(_, _, _), random_select(x, _, _), random_select(x, [a, b], _),
     random_select(_, foo, _), random_select(_, [a], _), random_permutation([], _),
     random_permutation(_, _), random_permutation([a|_], _), random_permutation(foo, _),
     random_permutation([a, b], [c, d]), random_perm2(a, b, c, _)]), answer(G, R)), G-R,
    [random_member(_, [])-no, random_member(_, _)-domain_error(not_less_than_one, 0),
     random_member(_, foo)-type_error(list, foo), random_member(a, [a])-random_member(a, [a]),
     random_member(z, [a, b])-no, random_member(A, [A])-random_member(A, [A]),
     random_select(_, [], _)-no, random_select(_, _, _)-instantiation_error,
     random_select(x, _, _)-instantiation_error, random_select(x, [a, b], _)-no,
     random_select(_, foo, _)-type_error(list, foo),
     random_select(a, [a], [])-random_select(a, [a], []),
     random_permutation([], [])-random_permutation([], []),
     random_permutation(_, _)-instantiation_error, random_permutation([a|_], _)-instantiation_error,
     random_permutation(foo, _)-type_error(list, foo), random_permutation([a, b], [c, d])-no,
     random_perm2(a, b, c, _)-no]).
law((member(G, [randset(0, 10, _), randset(5, 4, _), randset(4, 4, _), randset(-1, 4, _),
     randset(a, 4, _), randset(_, 4, _), randset(2, 0, _), randset(0, 0, _), randset(2, a, _),
     randset(2, 5.0, _), randseq(0, 3, _), randseq(-1, 3, _), randseq(a, 3, _), randseq(2, 0, _),
     randseq(_, 3, _), randseq(2, _, _), randseq(3, 1, _)]), answer(G, R)), G-R,
    [randset(0, 10, [])-randset(0, 10, []), randset(5, 4, _)-no,
     randset(4, 4, [1, 2, 3, 4])-randset(4, 4, [1, 2, 3, 4]), randset(-1, 4, _)-type_error(nonneg, -1),
     randset(a, 4, _)-type_error(nonneg, a), randset(_, 4, _)-instantiation_error, randset(2, 0, _)-no,
     randset(0, 0, [])-randset(0, 0, []), randset(2, a, _)-type_error(evaluable, a/0),
     randset(2, 5.0, _)-type_error(integer, 5.0), randseq(0, 3, [])-randseq(0, 3, []),
     randseq(-1, 3, _)-type_error(nonneg, -1), randseq(a, 3, _)-type_error(nonneg, a),
     randseq(2, 0, _)-no, randseq(_, 3, _)-instantiation_error, randseq(2, _, _)-instantiation_error,
     randseq(3, 1, _)-no]).
law((member(G, [random_subseq([], _, _), random_subseq(foo, _, _), random_subseq([a, b], [b, a], _),
     random_numlist(0, 1, 5, _), random_numlist(1, 1, 5, _), random_numlist(1.0, 1, 5, _),
     random_numlist(2, 1, 5, _), random_numlist(0.5, 5, 1, _), random_numlist(a, 1, 5, _),
     random_numlist(_, 1, 5, _), random_numlist(0.0, 1, 5, _)]), answer(G, R)), G-R,
    [random_subseq([], [], [])-random_subseq([], [], []), random_subseq(foo, _, _)-no,
     random_subseq([a, b], [b, a], _)-no, random_numlist(0, 1, 5, [])-random_numlist(0, 1, 5, []),
     random_numlist(1, 1, 5, [1, 2, 3, 4, 5])-random_numlist(1, 1, 5, [1, 2, 3, 4, 5]),
     random_numlist(1.0, 1, 5, [1, 2, 3, 4, 5])-random_numlist(1.0, 1, 5, [1, 2, 3, 4, 5]),
     random_numlist(2, 1, 5, _)-type_error(between(0.0, 1.0), 2),
     random_numlist(0.5, 5, 1, [])-random_numlist(0.5, 5, 1, []),
     random_numlist(a, 1, 5, _)-type_error(between(0.0, 1.0), a),
     random_numlist(_, 1, 5, _)-instantiation_error,
     random_numlist(0.0, 1, 5, [])-random_numlist(0.0, 1, 5, [])]).

% A chance.
law((member(G, [maybe(0), maybe(1), maybe(0.0), maybe(1.0), maybe(2), maybe(-1), maybe(a), maybe(_),
     maybe(0, 5), maybe(5, 5), maybe(6, 5), maybe(-1, 5), maybe(a, 5), maybe(1, 0), maybe(_, 5),
     maybe(1.5, 2)]), answer(G, R)), G-R,
    [maybe(0)-no, maybe(1)-maybe(1), maybe(0.0)-no, maybe(1.0)-maybe(1.0),
     maybe(2)-type_error(between(0.0, 1.0), 2), maybe(-1)-type_error(between(0.0, 1.0), -1),
     maybe(a)-type_error(between(0.0, 1.0), a), maybe(_)-instantiation_error, maybe(0, 5)-no,
     maybe(5, 5)-maybe(5, 5), maybe(6, 5)-domain_error(not_less_than_zero, 5-6),
     maybe(-1, 5)-type_error(nonneg, -1), maybe(a, 5)-type_error(nonneg, a),
     maybe(1, 0)-domain_error(not_less_than_zero, 0-1), maybe(_, 5)-instantiation_error,
     maybe(1.5, 2)-type_error(nonneg, 1.5)]).
law((findall(x, ( between(1, 2000, _), maybe(0.25) ), L), length(L, N), N > 300, N < 700), x, [x]).
law((findall(x, ( between(1, 2000, _), maybe(1, 4) ), L), length(L, N), N > 300, N < 700), x, [x]).
law((findall(x, ( between(1, 2000, _), maybe ), L), length(L, N), N > 700, N < 1300), x, [x]).

% The same start gives the same numbers.
same(Start, Goal, X) :- Start, copy_term(Goal-X, Goal1-X1), Goal, Start, Goal1, X == X1.
law(same(set_random(seed(42)), random(X), X), x, [x]).
law((numlist(1, 50, L), same(set_random(seed(42)), random_permutation(L, X), X)), x, [x]).
law(same(set_random(seed(f(x, 1))), random_between(1, 1000000, X), X), x,
    raises(type_error(seed, f(x, 1)))).
law((random_property(state(S)), same(set_random(state(S)), random(X), X)), x, [x]).
law((getrand(S), same(setrand(S), random(X), X)), x, [x]).
law(same(setrand(rand(1, 2, 3)), random(X), X), x, [x]).
law((set_random(seed(1)), random(X), set_random(seed(2)), random(Y), X =\= Y), x, [x]).
law((member(G, [set_random(seed(foo)), set_random(seed("abc")), set_random(seed(-3)),
     set_random(seed(1.5)), set_random(seed(100000000000000000000000000000)), set_random(seed(random)),
     set_random(seed(_)), set_random(state(foo)), set_random(state(_)), set_random(foo),
     set_random(foo(1)), set_random(_), random_property(foo), setrand(foo), setrand(_)]),
     answer(G, R)), G-R,
    [set_random(seed(foo))-type_error(seed, foo), set_random(seed("abc"))-type_error(seed, "abc"),
     set_random(seed(-3))-set_random(seed(-3)), set_random(seed(1.5))-type_error(seed, 1.5),
     set_random(seed(100000000000000000000000000000))-set_random(seed(100000000000000000000000000000)),
     set_random(seed(random))-set_random(seed(random)), set_random(seed(_))-instantiation_error,
     set_random(state(foo))-type_error(state, foo), set_random(state(_))-instantiation_error,
     set_random(foo)-type_error(random_option, foo),
     set_random(foo(1))-domain_error(random_option, foo(1)), set_random(_)-instantiation_error,
     random_property(foo)-no, setrand(foo)-type_error(state, foo), setrand(_)-instantiation_error]).

:- initialization(( check_laws(random_choices), halt )).
