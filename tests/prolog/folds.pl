% What a goal's answers come to: how many they are, their sum, the greatest and the
% least, all of them in a list, and whether something holds for each.
:- use_module(laws).
:- use_module(library(aggregate)).
:- use_module(library(apply)).
:- use_module(library(lists)).
:- dynamic noted/1, n/1.
:- discontiguous law/3.

note(X) :- assertz(noted(X)).
% The outcome of a goal and what it noted on the way
noted(Goal, Outcome, Notes) :-
    retractall(noted(_)),
    catch(( Goal -> Outcome = yes ; Outcome = no ), Ball,
          ( Ball = error(E, _) -> Outcome = E ; Outcome = Ball )),
    findall(X, retract(noted(X)), Notes).
each(Template, Goals, Outcomes) :-
    findall(O, ( member(Goal, Goals), outcome(Template, Goal, O) ), Outcomes).
outcome(Template, Goal, Outcome) :-
    catch(( Goal -> Outcome = Template ; Outcome = no ), error(E, _), Outcome = E).

n(1). n(2). n(3).
none(_) :- fail.
pair(a, 1). pair(b, 3). pair(c, 3). pair(d, 2).
word(pear). word(fig). word(apple). word(fig).
some(1). some(X) :- X = 2. some(_).
% How many
law(aggregate_all(count, n(_), N), N, [3]).
law(aggregate_all(count, none(_), N), N, [0]).
law(aggregate_all(count, ( member(X, [a, b, a]), X \== c ), N), N-X, [3-_]).
law(aggregate_all(count, some(X), N), N-X, [3-_]).
law(aggregate_all(count, true, N), N, [1]).
law(aggregate_all(count, ( n(X), n(Y), X < Y ), N), N, [3]).
law(aggregate_all(count, ( n(X), X >= 2, ! ), N), N, [1]).
law(aggregate_all(count, ( n(X) ; n(X) ), N), N, [6]).
law(( each(x, [aggregate_all(count, n(_), 3), aggregate_all(count, n(_), 2),
     aggregate_all(count, n(_), 3.0), aggregate_all(count, none(_), 0), aggregate_all(count, n(_), a)],
     R) ), R, [[x, no, no, x, no]]).
law(aggregate_all(count, between(1, 100000, _), N), N, [100000]).
law(( X = 2, aggregate_all(count, n(X), N) ), N, [1]).
law(( aggregate_all(count, n(X), N), X = here ), N-X, [3-here]).
law(( findall(X, n(X), L), length(L, N) ), L-N, [[1, 2, 3]-3]).
law(( each(L, [( findall(X, n(X), L), length(L, 3) ), ( findall(X, n(X), L), length(L, 2) ),
     ( findall(X, none(X), L), length(L, 0) ), ( L = [_, _|_], findall(X, n(X), L), length(L, _) ),
     ( L = [_, _], findall(X, n(X), L) ), ( L = [_|T], findall(X, n(X), L), length(T, 2) ),
     ( length(L, 3), findall(X, n(X), L) )], R) ), R,
    [[[1, 2, 3], no, [], [1, 2, 3], no, [1, 2, 3], [1, 2, 3]]]).
law(( findall(X, n(X), L), length(L, N), L = [F|_], F = 1 ), N, [3]).
law(( findall(Y, some(Y), L), length(L, N), last(L, V), V = z ), N-L, [3-[1, 2, z]]).

% The sum
law(( member(L, [[], [1], [1, 2, 3], [1, 2.5], [0.1, 0.2, 0.3], [0.3, 0.2, 0.1], [1r3, 1r6], [1r3, 0.5],
     [9007199254740993, 0.0], [1.0e308, 1.0e308, -1.0e308], [-0.0], [2 + 3, 4 * 5],
     [100000000000000000000, 1], [max(1, 2)], ["a"], [[7]]]),
     each(S, [aggregate_all(sum(X), member(X, L), S), sum_list(L, S)], R) ), L-R,
    [[]-[0, 0], [1]-[1, 1], [1, 2, 3]-[6, 6], [1, 2.5]-[3.5, 3.5],
     [0.1, 0.2, 0.3]-[0.6000000000000001, 0.6000000000000001], [0.3, 0.2, 0.1]-[0.6, 0.6],
     [1r3, 1r6]-[1r2, 1r2], [1r3, 0.5]-[0.8333333333333333, 0.8333333333333333],
     [9007199254740993, 0.0]-[9007199254740992.0, 9007199254740992.0],
     [1.0e+308, 1.0e+308, -1.0e+308]-[evaluation_error(float_overflow),
     evaluation_error(float_overflow)], [-0.0]-[0.0, 0.0], [2+3, 4*5]-[25, 25],
     [100000000000000000000, 1]-[100000000000000000001, 100000000000000000001], [max(1, 2)]-[2, 2],
     ["a"]-[97, 97], [[7]]-[7, 7]]).
law(( member(L, [[a], [1, a, 2], [1, _], [foo(1)], [1, "ab"], [1, [1, 2]], [1, []]]),
     each(S, [aggregate_all(sum(X), member(X, L), S), sum_list(L, S)], R) ), L-R,
    [[a]-[type_error(evaluable, a/0), type_error(evaluable, a/0)],
     [1, a, 2]-[type_error(evaluable, a/0), type_error(evaluable, a/0)],
     [1, _]-[instantiation_error, instantiation_error],
     [foo(1)]-[type_error(evaluable, foo/1), type_error(evaluable, foo/1)],
     [1, "ab"]-[type_error(character, "ab"), type_error(character, "ab")],
     [1, [1, 2]]-[type_error(character, [1, 2]), type_error(character, [1, 2])],
     [1, []]-[type_error(evaluable, []), type_error(evaluable, [])]]).
law(aggregate_all(sum(X * X), n(X), S), S, [14]).
law(aggregate_all(sum(X / 2), n(X), S), S, [3.0]).
law(aggregate_all(sum(1), n(_), S), S, [3]).
law(( Y = 10, aggregate_all(sum(X + Y), n(X), S) ), S, [36]).
law(aggregate_all(sum(Y), n(_), S), Y-S, raises(instantiation_error)).
law(( each(x, [aggregate_all(sum(X), n(X), 6), aggregate_all(sum(X), n(X), 6.0),
     aggregate_all(sum(X), n(X), 7), aggregate_all(sum(X), n(X), 3 + 3),
     aggregate_all(sum(X), none(X), 0)], R) ), R, [[x, no, no, no, x]]).
law(aggregate_all(sum(X), between(1, 100000, X), S), S, [5000050000]).
law(aggregate_all(sum(X / 10), between(1, 1000, X), S), S, [50050.0]).
law(( numlist(1, 1000, L), findall(Y, ( member(X, L), Y is X / 10 ), M), sum_list(M, S) ), S,
    [50050.0]).
law(( findall(X, n(X), L), sum_list(L, S), sumlist(L, T) ), S-T, [6-6]).

% An error comes when its answer comes, and nothing is asked after it.
law(noted(aggregate_all(sum(X), ( member(X, [1, a, 2]), note(X) ), _), O, L), O-L,
    [type_error(evaluable, a/0)-[1, a]]).
law(noted(aggregate_all(max(X), ( member(X, [1, a, 2]), note(X) ), _), O, L), O-L,
    [type_error(evaluable, a/0)-[1, a]]).
law(noted(aggregate_all(min(X), ( member(X, [1, _, 2]), note(X) ), _), O, L), O-L,
    [instantiation_error-[1, _]]).
law(noted(aggregate_all(count, ( n(X), note(X), X >= 2, throw(enough) ), _), O, L), O-L,
    [enough-[1, 2]]).
law(noted(aggregate_all(bag(X), ( n(X), note(X), X >= 2, throw(enough) ), _), O, L), O-L,
    [enough-[1, 2]]).
law(noted(aggregate_all(count, ( n(X), note(X), Y is X / 0, note(Y) ), _), O, L), O-L,
    [evaluation_error(zero_divisor)-[1]]).
law(noted(( findall(X, ( n(X), note(X), X >= 2, throw(enough) ), L), length(L, _) ), O, N), O-N,
    [enough-[1, 2]]).
law(noted(( findall(X, ( member(X, [1, a, 2]), note(X) ), L), sum_list(L, _) ), O, N), O-N,
    [type_error(evaluable, a/0)-[1, a, 2]]).
law(noted(aggregate_all(count, ( n(X), note(X), X >= 2, ! ), 1), O, L), O-L, [yes-[1, 2]]).
law(noted(aggregate_all(count, ( n(X), note(X) ), 1), O, L), O-L, [no-[1, 2, 3]]).
law(noted(( aggregate_all(count, ( n(X), note(X) ), N), note(count(N)) ), O, L), O-L,
    [yes-[1, 2, 3, count(3)]]).
law(noted(aggregate_all(sum(X), ( n(X), note(in(X)), X \== 2, note(out(X)) ), S), O, L), O-S-L,
    [yes-4-[in(1), out(1), in(2), in(3), out(3)]]).
% The greatest and the least by value, where a float wins over an integer of its value
law(( each(M, [aggregate_all(max(X), n(X), M), aggregate_all(min(X), n(X), M),
     aggregate_all(max(X), none(X), M), aggregate_all(min(X), none(X), M),
     aggregate_all(max(X * -1), n(X), M), aggregate_all(max(7), n(_), M)], R) ), R,
    [[3, 1, no, no, -1, 7]]).
law(( member(L, [[1, 2, 2.0], [1, 2.0, 2], [2, 2.0], [2.0, 2], [1, 1.0, 0.5], [1r2, 0.5], [0.5, 1r2],
     [0.0, -0.0], [-0.0, 0.0], [0, -0.0], [100000000000000000000, 1.0e20],
     [9007199254740993, 9007199254740992.0]]), each(M, [aggregate_all(max(X), member(X, L), M),
     aggregate_all(min(X), member(X, L), M), max_list(L, M), min_list(L, M)], R) ), L-R,
    [[1, 2, 2.0]-[2.0, 1, 2.0, 1], [1, 2.0, 2]-[2.0, 1, 2.0, 1], [2, 2.0]-[2.0, 2.0, 2.0, 2.0],
     [2.0, 2]-[2.0, 2.0, 2.0, 2.0], [1, 1.0, 0.5]-[1.0, 0.5, 1.0, 0.5], [1r2, 0.5]-[0.5, 0.5, 0.5, 0.5],
     [0.5, 1r2]-[0.5, 0.5, 0.5, 0.5], [0.0, -0.0]-[0.0, -0.0, 0.0, -0.0],
     [-0.0, 0.0]-[0.0, -0.0, 0.0, -0.0], [0, -0.0]-[0, -0.0, 0, -0.0],
     [100000000000000000000, 1.0e+20]-[1.0e+20, 1.0e+20, 1.0e+20, 1.0e+20],
     [9007199254740993, 9007199254740992.0]-[9007199254740992.0, 9007199254740992.0, 9007199254740992.0,
     9007199254740992.0]]).
law(( member(L, [[1.0, 1.5NaN], [1.5NaN, 1.0], [1, 1.5NaN, 2], [inf, 1], [1, -inf]]), each(M,
     [aggregate_all(max(X), member(X, L), M), aggregate_all(min(X), member(X, L), M)], R) ), L-R,
    [[1.0, 1.5NaN]-[1.5NaN, 1.5NaN], [1.5NaN, 1.0]-[1.5NaN, 1.5NaN], [1, 1.5NaN, 2]-[1.5NaN, 1.5NaN],
     [inf, 1]-[1.0Inf, 1], [1, -inf]-[1, -1.0Inf]]).
law(( member(L, [[a], [a, b], [b, a], [a, 1], [1, a], ["a", "b"], [f(1), f(2)], [_], [1, _], [2 + 3, 4],
     ["a"], [[7]], [[1, 2]], [e, pi]]), each(M, [aggregate_all(max(X), member(X, L), M),
     aggregate_all(min(X), member(X, L), M)], R) ), L-R,
    [[a]-[type_error(evaluable, a/0), type_error(evaluable, a/0)],
     [a, b]-[type_error(evaluable, a/0), type_error(evaluable, a/0)],
     [b, a]-[type_error(evaluable, b/0), type_error(evaluable, b/0)],
     [a, 1]-[type_error(evaluable, a/0), type_error(evaluable, a/0)],
     [1, a]-[type_error(evaluable, a/0), type_error(evaluable, a/0)], ["a", "b"]-[98, 97],
     [f(1), f(2)]-[type_error(evaluable, f/1), type_error(evaluable, f/1)],
     [_]-[instantiation_error, instantiation_error], [1, _]-[instantiation_error, instantiation_error],
     [2+3, 4]-[5, 4], ["a"]-[97, 97], [[7]]-[7, 7],
     [[1, 2]]-[type_error(character, [1, 2]), type_error(character, [1, 2])],
     [e, pi]-[3.141592653589793, 2.718281828459045]]).
law(( member(L, [[], [a], [1, a], [_], [2 + 3, 4], ["a"]]),
     each(M, [max_list(L, M), min_list(L, M)], R) ), L-R,
    [[]-[no, no], [a]-[a, a], [1, a]-[type_error(evaluable, a/0), type_error(evaluable, a/0)],
     [_]-[_, _], [2+3, 4]-[5, 4], ["a"]-["a", "a"]]).
law(( member(L, [[], [a], [a, b, 1], [1, 2.0, 2], [1, 1.0], [1.0, 1], [_, a], [f(x), "s", g]]),
     each(M, [max_member(M, L), min_member(M, L)], R) ), L-R,
    [[]-[no, no], [a]-[a, a], [a, b, 1]-[b, 1], [1, 2.0, 2]-[2, 1], [1, 1.0]-[1, 1.0],
     [1.0, 1]-[1, 1.0], [_, a]-[a, _], [f(x), "s", g]-[f(x), "s"]]).
law(( each(x, [aggregate_all(max(X), n(X), 3), aggregate_all(max(X), n(X), 3.0),
     aggregate_all(max(X), n(X), 2), aggregate_all(max(X), n(X), 2 + 1),
     aggregate_all(min(X), none(X), _)], R) ), R, [[x, no, no, no, no]]).
law(( Y = 2, aggregate_all(max(X - Y), ( n(X), X \== Y ), M) ), M, [1]).

% With a witness, which is that of the first among equal ones
law(( each(M, [aggregate_all(max(X, W), pair(W, X), M), aggregate_all(min(X, W), pair(W, X), M),
     aggregate_all(max(X, W), ( pair(W, X), X > 5 ), M),
     aggregate_all(max(X, W-Y), ( pair(W, Y), X is Y * 2 ), M)], R) ), R,
    [[max(3, b), min(1, a), no, max(6, b-3)]]).
law(aggregate_all(max(X, W), member(X-W, [1-a, 2-b, 2.0-c, 2-d]), M), M, [max(2, b)]).
law(aggregate_all(max(X, W), member(X-W, [1-a, 2.0-b, 2-c]), M), M, [max(2.0, b)]).
law(aggregate_all(min(X, W), member(X-W, [1.0-a, 1-b, 2-c]), M), M, [min(1.0, a)]).
law(aggregate_all(max(X, f(W, V, V)), member(X-W, [1-_, 3-a, 2-b]), M), M, [max(3, f(a, A, A))]).
law(aggregate_all(max(X, W), member(X-W, [1-a, 2-f(_, Z, Z)]), M), M-Z, [max(2, f(_, A, A))-_]).
law(( aggregate_all(max(X, W), member(X-W, [1-a, 2-b]), M), M = max(A, B) ), A-B, [2-b]).
law(( each(A-B, [aggregate_all(max(X, W), pair(W, X), max(A, B)),
     aggregate_all(max(X, W), pair(W, X), max(3, B)), aggregate_all(max(X, W), pair(W, X), max(A, c)),
     aggregate_all(max(X, W), pair(W, X), max(2, B)), aggregate_all(max(X, W), pair(W, X), A-B)],
     R) ), R, [[3-b, _-b, no, no, no]]).
law(( member(L, [[], [1-x, a-y], [1-x, _-y], [1-x, 0.5-y, 1r3-z]]), each(M,
     [aggregate_all(max(X, W), member(X-W, L), M), aggregate_all(min(X, W), member(X-W, L), M)],
     R) ), L-R,
    [[]-[no, no], [1-x, a-y]-[type_error(evaluable, a/0), type_error(evaluable, a/0)],
     [1-x, _-y]-[instantiation_error, instantiation_error],
     [1-x, 0.5-y, 1r3-z]-[max(1, x), min(1r3, z)]]).
law(noted(aggregate_all(max(X, W), ( member(X-W, [1-a, 3-b, 2-c]), note(W) ), M), O, L), O-M-L,
    [yes-max(3, b)-[a, b, c]]).

% All of them, as copies: the variables of an answer stay its own.
law(( each(B, [aggregate_all(bag(X), word(X), B), aggregate_all(set(X), word(X), B),
     aggregate_all(bag(X), none(X), B), aggregate_all(set(X), none(X), B)], R) ), R,
    [[[pear, fig, apple, fig], [apple, fig, pear], [], []]]).
law(aggregate_all(bag(X-Y), member(X, [a, Y, _, f(Y)]), B), B, [[a-_, A-A, _-_, f(B)-B]]).
law(aggregate_all(set(X), member(X, [2, 1.0, 1, b, "b", f(a), a, _, 2]), B), B,
    [[_, 1.0, 1, 2, "b", a, b, f(a)]]).
law(( aggregate_all(bag(X-Y), ( member(X, [1, 2]), Y = f(Z, Z) ), B), Z = z ), B,
    [[1-f(A, A), 2-f(B, B)]]).
law(( findall(X-Z, member(X, [1, 2]), L), L = [_-A, _-B], A = 1 ), A-B-Z, [1-_-_]).
law(( each(x, [aggregate_all(bag(X), n(X), [1|T]), aggregate_all(bag(X), n(X), [1, 2]),
     aggregate_all(set(X), word(X), [apple, fig, pear]), aggregate_all(set(X), word(X), [pear|_])],
     R) ), R-T, [[x, no, x, no]-_]).
law(( freeze(V, true), aggregate_all(bag(V), n(_), B), B = [A, _, _], frozen(A, G),
     G = freeze(_, H) ), H, [user:true]).
law(( freeze(V, true), aggregate_all(max(X, V), n(X), max(_, W)), frozen(W, G), G = freeze(_, H) ), H,
    [user:true]).
law(( aggregate_all(bag(X), ( member(X, [1, 2]), X = Y ), B) ), B-Y, [[1, 2]-_]).

% Several things at once
law(( aggregate_all(r(count, sum(X), max(X), min(X), bag(X), set(X)), member(X, [2, 3, 2]), R) ), R,
    [r(3, 7, 3, 2, [2, 3, 2], [2, 3])]).
law(( each(R, [aggregate_all(r(count, sum(X)), none(X), R), aggregate_all(r(count, max(X)), none(X), R),
     aggregate_all(r(bag(X), set(X)), none(X), R),
     aggregate_all(r(max(X, W), min(X, W)), pair(W, X), R), aggregate_all([count, max(X)], n(X), R),
     aggregate_all(count-count, n(_), R), aggregate_all(r(s(count), max(X)), n(X), R)], L) ), L,
    [[r(0, 0), no, r([], []), r(max(3, b), min(1, a)), domain_error(aggregate_template, [max(_)]), 3-3,
     domain_error(aggregate_template, s(count))]]).
law(( each(R, [aggregate_all(r(count, max(X)), n(X), r(3, 3)),
     aggregate_all(r(count, max(X)), n(X), r(_, 2)), aggregate_all(r(count, max(X)), n(X), s(_, _)),
     aggregate_all(r, n(_), R), aggregate_all(foo(a), n(X), R), aggregate_all(3, n(_), R),
     aggregate_all(_, n(_), R)], L) ), L,
    [[_, no, no, domain_error(aggregate_template, r), domain_error(aggregate_template, a),
     type_error(aggregate_template, 3), instantiation_error]]).
law(( aggregate_all(r(max(X), max(X, X)), member(X, [1, 2.0, 2]), R) ), R, [r(2.0, max(2.0, 2.0))]).

% Only different answers count, by the term that is named.
law(( each(R, [aggregate_all(count, X, member(X, [a, b, a, _, _]), R),
     aggregate_all(sum(X), X, member(X, [1, 1.0, 1, 2]), R),
     aggregate_all(sum(X), X-Y, member(X-Y, [1-a, 1-b, 1-a]), R),
     aggregate_all(max(X), Y, member(X-Y, [1-a, 5-a, 2-b]), R),
     aggregate_all(max(X, Y), X, member(X-Y, [1-a, 2-b, 2-c]), R),
     aggregate_all(bag(X), Y, member(X-Y, [b-1, a-1, c-2]), R),
     aggregate_all(set(X), Y, member(X-Y, [b-1, a-1, c-2, b-2]), R),
     aggregate_all(count, X, none(X), R), aggregate_all(max(X), X, none(X), R)], L) ), L,
    [[4, 4.0, 2, 5, max(2, b), [a, b, c], [a, b, c], 0, no]]).
% aggregate/3 gives one result for each binding of the variables that it does not name,
% and fails without an answer.
law(aggregate(count, pair(X, Y), N), X-Y-N, [a-1-1, b-3-1, c-3-1, d-2-1]).
law(aggregate(count, X^pair(X, Y), N), Y-N, [1-1, 2-1, 3-2]).
law(aggregate(count, X^Y^pair(X, Y), N), N, [4]).
law(aggregate(count, none(_), N), N, []).
law(aggregate(sum(Y), X^pair(X, Y), S), S-Y, [9-_]).
law(aggregate(max(Y, X), pair(X, Y), M), M, [max(3, b)]).
law(aggregate(bag(X), pair(X, Y), B), Y-B, [1-[a], 2-[d], 3-[b, c]]).
law(aggregate(set(X), word(X), B), B, [[apple, fig, pear]]).
law(aggregate(r(count, max(X), bag(Y)), pair(Y, X), R), R, [r(4, 3, [a, b, c, d])]).
law(aggregate(count, X, X^Y^member(X-Y, [a-1, b-1, a-2]), N), N, [2]).
law(aggregate(sum(X), X, member(X-Y, [1-a, 1-a, 2-a, 2-b]), S), Y-S, [a-3, b-2]).
law(aggregate(max(Y), X, pair(X, Y), M), M, [3]).

% All answers in a list
law(( findall(X, n(X), L, T), T = [end] ), L, [[1, 2, 3, end]]).
law(( findall(X, none(X), L, T) ), L-T, [A-A]).
law(( findall(X-Y, ( n(X), findall(Y, ( n(Y), Y < X ), Y) ), L) ), L, [[1-[], 2-[1], 3-[1, 2]]]).
law(( findall(X, ( n(X) ; member(X, [z]), ! ; X = never ), L) ), L, [[1, 2, 3, z]]).
law(noted(( findall(X, ( n(X), note(X) ), [_, _]) ), O, L), O-L, [no-[1, 2, 3]]).
law(noted(( findall(X, ( n(X), note(X) ), [_|foo]) ), O, L), O-L, [no-[1, 2, 3]]).
law(( findall(X, ( member(X, [1, 2, 3, 4]), 0 is X mod 2 ), L), sum_list(L, S), max_list(L, M),
     length(L, N) ), r(L, S, M, N), [r([2, 4], 6, 4, 2)]).
law(( findall(X-Y, pair(Y, X), L), max_member(M, L), min_member(K, L), msort(L, S),
     last(L, E) ), r(M, K, S, E), [r(3-c, 1-a, [1-a, 2-d, 3-b, 3-c], 2-d)]).
law(( findall(X, none(X), L), sum_list(L, S), length(L, N) ), S-N, [0-0]).
law(( findall(X, none(X), L), max_list(L, S) ), S, []).

% Something for each answer: no binding is kept, and a cut stays inside.
law(noted(forall(n(X), note(X)), O, L), O-X-L, [yes-_-[1, 2, 3]]).
law(noted(forall(n(X), ( note(X), X < 2 )), O, L), O-X-L, [no-_-[1, 2]]).
law(noted(forall(none(X), note(X)), O, L), O-X-L, [yes-_-[]]).
law(noted(forall(( n(X), note(in(X)), ! ), note(out(X))), O, L), O-X-L, [yes-_-[in(1), out(1)]]).
law(noted(forall(n(X), ( member(Y, [1, 2, 3]), note(X-Y), Y >= X, ! )), O, L), O-X-L,
    [yes-_-[1-1, 2-1, 2-2, 3-1, 3-2, 3-3]]).
law(noted(forall(n(X), ( note(X), X < 2 -> true ; throw(big(X)) )), O, L), O-L, [big(2)-[1, 2]]).
law(noted(( n(X), forall(( n(Y), Y < X ), ( note(X-Y), Y < 2 )), note(all(X)), X >= 3 ), O, L), O-L,
    [no-[all(1), 2-1, all(2), 3-1, 3-2]]).
law(noted(\+ ( n(X), \+ ( note(X), X < 3 ) ), O, L), O-X-L, [no-_-[1, 2, 3]]).
law(( X = 2, forall(n(X), X == 2) ), X, [2]).
law(( forall(member(X, [1, 2]), nb_setval(folds_last, X)), nb_getval(folds_last, V) ), V, [2]).

% foldl passes a value along lists of one length. The value may stay open.
sums(X, S0, S) :- S is S0 + X.
pairs_of(X, Y, L, [X-Y|L]).
early(X, S0, S) :- ( S0 = done(_) -> S = S0 ; X > 2 -> S = done(X) ; S = S0 ).
law(( each(S, [foldl(sums, [1, 2, 3], 0, S), foldl(sums, [], 7, S), foldl(sums, [1, 2], 0, 4),
     foldl(early, [1, 2, 3, 4], start, S), foldl(sums, [1, a], 0, S), foldl(sums, [1, 2], _, S),
     foldl(pairs_of, [1, 2], [a, b], [], S), foldl(pairs_of, [1, 2], [a], [], S),
     foldl(no_such_goal, [], 0, S), foldl(no_such_goal, [1], 0, S)], R) ), R,
    [[6, 7, no, done(3), type_error(evaluable, a/0), instantiation_error, [2-b, 1-a], no, 0,
     existence_error(procedure, no_such_goal/3)]]).
law(( foldl([X, L, [X|L]]>>true, [1, 2, 3], [], R) ), R, [[3, 2, 1]]).
law(( foldl(append, [[c], [b], [a]], [], R) ), R, [[a, b, c]]).
law(( foldl(some_step, [x, y], S, T) ), S-T, [a-e, b-d]).
some_step(x, a, b). some_step(x, b, c). some_step(y, c, d). some_step(y, b, e).
law(( L = [_, _], foldl(some_step, L, a, T) ), L-T, [[x, x]-c, [x, y]-e]).
law(noted(foldl([X, A, B]>>( note(X), B is A + X ), [1, 2, x, 3], 0, _), O, L), O-L,
    [type_error(evaluable, x/0)-[1, 2, x]]).
% The goal of foldall/4 binds what the first argument uses.
law(foldall([A, B]>>( B is A * 10 + X ), n(X), 0, S), S, [123]).
law(foldall([A, [X|A]]>>true, none(X), [], S), S, [[]]).
law(foldall(collected(X), n(X), [], S), X-S, [_-[3, 2, 1]]).
law(foldall(collected(X), n(X), [], [_, _, F]), F, [1]).
% Each value for an answer replaces the one before it, so the last one stays.
more_or_less(X, A, B) :- ( B is A+X ; B is A-X ).
law(foldall(more_or_less(X), member(X, [1,2,3]), 0, S), S, [-6]).
law(foldall(more_or_less(X), member(X, []), 7, S), S, [7]).
law(noted(foldall([A, B]>>( note(X), B is A + X ), member(X, [1, 2, x, 3]), 0, _), O, L), O-L,
    [type_error(evaluable, x/0)-[1, 2, x]]).
law(noted(foldall([A, B]>>( note(X), X < 3, B = A ), n(X), 0, _), O, L), O-L, [yes-[1, 2, 3]]).
collected(X, L, [X|L]).

% Over facts: what the arguments of the call are, and what the facts have there
:- dynamic([v/2, some_open/2, gone/1]).
v(1, a). v(1.0, b). v("1", c). v(f(x), d). v(f(y), e). v(1, a). v([], f). v('[]', g). v([1, 2], h). v(100000000000000000000, i).
v(1r2, j). v(f(1), 7). v(x, 5). v(x, 2.5). v(y, 1r3).
some_open(1, a). some_open(_, b). some_open(X, X). some_open(2, c).
law(( member(K, [1, 1.0, "1", f(x), f(z), [], '[]', [1, 2], 100000000000000000000, 1r2, f(_), z]),
      aggregate_all(count, v(K, _), N), findall(X, v(K, X), L) ), K-N-L,
    [1-2-[a, a], 1.0-1-[b], "1"-1-[c], f(x)-1-[d], f(z)-0-[], []-1-[f], '[]'-1-[g], [1, 2]-1-[h],
     100000000000000000000-1-[i], 1r2-1-[j], f(_)-3-[d, e, 7], z-0-[]]).
law(( aggregate_all(count, v(X, X), N), aggregate_all(count, v(_, _), M), aggregate_all(count, v(_, a), K) ), N-M-K, [0-15-2]).
law(( aggregate_all(sum(X), v(x, X), S), aggregate_all(max(X), v(x, X), A), aggregate_all(min(X), v(x, X), B) ), S-A-B, [7.5-5-2.5]).
law(aggregate_all(sum(X), v(_, X), S), S, raises(type_error(evaluable, a/0))).
law(( each(N, [aggregate_all(count, some_open(1, _), N), aggregate_all(count, some_open(2, _), N), aggregate_all(count, some_open(_, _), N)], L) ),
    L, [[3, 3, 4]]).
law(findall(X-Y, some_open(X, Y), L), L, [[1-a, _-b, A-A, 2-c]]).
law(( B = got(5), findall(r(X, B, B), n(X), L) ), L, [[r(1, got(5), got(5)), r(2, got(5), got(5)), r(3, got(5), got(5))]]).
law(( findall(r(X, Y, Y, Z), n(X), L), Y = 1, Z = 2 ), L, [[r(1, A1, A1, _), r(2, A2, A2, _), r(3, A3, A3, _)]]).
law(( X = 2, findall(X, n(X), L), findall(Y, n(X), M) ), L-M-Y, [[2]-[_]-_]).
law(( freeze(X, fail), findall(X, n(X), L) ), L, [[]]).
law(( freeze(Y, true), findall(X-Y, n(X), [_-Z|_]), frozen(Z, G), G \== true -> R = waits ; R = free ), R, [waits]).
law(findall(X, other_module:n(X), L), L, [[1, 2, 3]]).
law(findall(X, 3:n(X), _), x, raises(type_error(atom, 3))).
law(findall(X, nobody_defines_it(X), _), x, raises(existence_error(procedure, nobody_defines_it/1))).
law(findall(X, gone(X), L), L, [[]]).
law(( assertz(gone(1)), assertz(gone(2)), retract(gone(1)), findall(X, gone(X), L),
      \+ ( transaction(( assertz(gone(3)), findall(X, gone(X), M), nb_setval(seen, M), fail )) ), nb_getval(seen, S), findall(X, gone(X), K),
      retractall(gone(_)) ), L-S-K, [[2]-[2, 3]-[2]]).
law(( bagof(X, n(X), L), setof(X, w2(X), M) ), L-M, [[1, 2, 3]-[a, b]]).
w2(b). w2(a). w2(b).

% Each answer gives the value of the expression, also if there is only one answer
law(( member(T-Xs, [max(X)-[1+1], max(X)-[1+1, 1], max(X*2)-[3], max(X*2)-[1, 3], min(X*2)-[3], min(X*2)-[3, 1+1], sum(X*2)-[3]]),
      aggregate(T, member(X, Xs), N), aggregate_all(r(T), member(X, Xs), M) ), N-M,
    [2-r(2), 2-r(2), 6-r(6), 6-r(6), 6-r(6), 4-r(4), 6-r(6)]).
law(( aggregate(r(max(X), min(X, w), count), member(X, [2+1, 5-1]), R) ), R, [r(4, min(3, w), 2)]).
law(aggregate(max(X), member(X, [a]), N), N, raises(type_error(evaluable, a/0))).
law(aggregate(max(X), Y^member(X-Y, [1-a, 2+1-b]), N), N, [3]).
law(aggregate(max(X), member(X-Y, [1-a, 2+1-b, 7-a]), N), Y-N, [a-7, b-3]).

% One fold in the goal of another, and a goal that changes what it runs over
law(( aggregate_all(bag(X-N), ( n(X), aggregate_all(count, ( n(Y), Y < X ), N) ), B) ), B,
    [[1-0, 2-1, 3-2]]).
law(( aggregate_all(max(S, X), ( n(X), aggregate_all(sum(Y), ( n(Y), Y \== X ), S) ), M) ), M,
    [max(5, 1)]).
law(( aggregate_all(count, ( n(X), \+ aggregate_all(count, ( n(Y), Y < X ), 0) ), N) ), N, [2]).
law(( aggregate_all(count, ( n(X), forall(n(Y), Y =< X) ), N) ), N, [1]).
law(( aggregate_all(sum(S), ( n(X), findall(Y, ( n(Y), Y > X ), L), sum_list(L, S) ), T) ), T, [8]).
law(( aggregate_all(count, ( n(X), aggregate_all(max(Y), ( n(Y), Y < X ), _) ), N) ), N, [2]).
:- dynamic row/1.
rows(L) :- retractall(row(_)), forall(member(X, L), assertz(row(X))).
law(( rows([1, 2]), aggregate_all(count, ( row(X), Y is X + 10, assertz(row(Y)) ), N),
     findall(X, row(X), L) ), N-L, [2-[1, 2, 11, 12]]).
law(( rows([1, 2, 3]), aggregate_all(sum(X), ( row(X), Y is X + 1, retractall(row(Y)) ), S),
     findall(X, row(X), L) ), S-L, [6-[1]]).
law(( rows([1, 2, 3]), aggregate_all(count, retract(row(_)), N), aggregate_all(count, row(_), M) ), N-M,
    [3-0]).
law(( rows([1, 2]), forall(row(X), ( Y is X * 2, assertz(row(Y)) )), findall(X, row(X), L) ), L,
    [[1, 2, 2, 4]]).
law(( rows([1, 2, 3]), findall(X, ( row(X), retract(row(3)) ), L), length(L, N) ), L-N, [[1]-1]).

% What is done on the way stays, whether the answers are counted or thrown away.
law(( rows([]), aggregate_all(count, ( n(X), assertz(row(X)), X > 1 ), N), findall(X, row(X), L) ), N-L,
    [2-[1, 2, 3]]).
law(( rows([]), catch(aggregate_all(sum(X), ( n(X), assertz(row(X)), X > 1, throw(stop) ), _), stop,
     true), findall(X, row(X), L) ), L, [[1, 2]]).
law(( nb_setval(folds_n, 0), aggregate_all(count, ( n(_), nb_getval(folds_n, V), W is V + 1,
     nb_setval(folds_n, W) ), N), nb_getval(folds_n, E) ), N-E, [3-3]).
law(( b_setval(folds_b, 0), aggregate_all(count, ( n(X), b_setval(folds_b, X) ), N),
     b_getval(folds_b, E) ), N-E, [3-0]).
law(noted(aggregate_all(count, setup_call_cleanup(true, n(_), note(cleaned)), N), O, L), O-N-L,
    [yes-3-[cleaned]]).
law(noted(aggregate_all(count, ( setup_call_cleanup(true, n(X), note(cleaned)), X >= 2, ! ), N), O,
    L), O-N-L, [yes-1-[cleaned]]).
law(noted(aggregate_all(count, ( n(_), setup_call_cleanup(true, n(X), note(cleaned)), X >= 2,
    throw(stop) ), _), O, L), O-L, [stop-[cleaned]]).
% The result may be a variable of the goal, or one that others wait for.
law(aggregate_all(count, n(N), N), N, [3]).
law(aggregate_all(max(X), n(X), X), X, [3]).
law(aggregate_all(max(X, X), n(X), max(X, Y)), X-Y, [3-3]).
law(aggregate_all(bag(X), n(X), X), X, [[1, 2, 3]]).
law(findall(X, n(X), X), X, [[1, 2, 3]]).
law(( findall(X, n(X), L), length(L, X) ), X, [3]).
law(aggregate_all(sum(X), ( n(X), X \== S ), S), S, [6]).
law(noted(( freeze(N, note(woken(N))), aggregate_all(count, ( n(X), note(X) ), N) ), O, L), O-N-L,
    [yes-3-[1, 2, 3, woken(3)]]).
law(noted(( freeze(M, note(woken)), aggregate_all(max(X, W), ( pair(W, X), note(X) ), max(M, _)) ), O,
    L), O-M-L, [yes-3-[1, 3, 3, 2, woken]]).
law(( dif(N, 3), aggregate_all(count, n(_), N) ), N, []).
law(( dif(N, 4), aggregate_all(count, n(_), N) ), N, [3]).
law(noted(( freeze(X, note(got(X))), aggregate_all(count, n(X), N) ), O, L), O-N-L,
    [yes-3-[got(1), got(2), got(3)]]).
law(( dif(X, 2), aggregate_all(sum(X), n(X), S), findall(X, n(X), L) ), S-L, [4-[1, 3]]).
law(( dif(X, 2), findall(X, member(X, [1, _, 3]), [_, V, _]), V = 2 ), V, []).

% None of them leaves a choice.
ends(Goal, How) :- call_cleanup(Goal, D = true), ( D == true -> How = once ; How = open ), !.
law(( member(G, [aggregate_all(count, n(_), _), aggregate_all(sum(X), n(X), _),
     aggregate_all(max(X), n(X), _), aggregate_all(min(X, W), pair(W, X), _),
     aggregate_all(bag(X), n(X), _), aggregate_all(r(count, set(X)), n(X), _), findall(X, n(X), _),
     findall(X, n(X), _, _), forall(n(_), true), foldl(sums, [1, 2], 0, _),
     ( findall(X, n(X), L), length(L, _) ), ( findall(X, n(X), L), sum_list(L, _) ),
     ( findall(X, n(X), L), max_list(L, _) ), ( findall(X, n(X), L), last(L, _) ),
     ( findall(X, n(X), L), nth1(2, L, _) ), ( findall(X, n(X), L), memberchk(3, L) ),
     ( findall(X, n(X), L), member(3, L) ), aggregate_all(count, X, n(X), _),
     foldall([A, B]>>( B = A ), n(_), 0, _)]), ends(G, H) ), H,
    [once, once, once, once, once, once, once, once, once, once, once, once, once, once, once, once,
     once, once, once]).
law(( aggregate(count, X^n(X), N), ! ), N, [3]).

% The goal runs in the module of the caller, whatever stands around it.
counter:n(z).
counter:(total(N) :- aggregate_all(count, n(_), N)).
counter:(all(L) :- findall(X, n(X), L)).
counter:(every(X) :- forall(n(Y), Y == X)).
counter:(asked(Goal, N) :- aggregate_all(count, Goal, N)).
counter:count_here(N) :- aggregate_all(count, n(_), N).
law(( counter:total(A), counter:all(B), ( counter:every(z) -> C = yes ; C = no ),
     counter:count_here(D) ), A-B-C-D, [1-[z]-yes-3]).
law(( aggregate_all(count, counter:n(_), A), counter:aggregate_all(count, n(_), B),
     counter:asked(n(_), C), counter:asked(user:n(_), D) ), A-B-C-D, [1-1-1-3]).

% Goals that are none
law(( member(G, [_, 3, ( n(_), 3 ), "n", no_such_goal, ( n(X), no_such_goal(X) ),
     ( fail, no_such_goal ), ( n(_), _ )]), each(yes, [aggregate_all(count, G, _), findall(x, G, _),
     forall(G, true), forall(n(_), G)], R) ), R,
    [[instantiation_error, instantiation_error, instantiation_error, instantiation_error],
     [type_error(callable, 3), type_error(callable, 3), type_error(callable, 3),
     type_error(callable, 3)], [type_error(callable, (n(_), 3)), type_error(callable, (n(_), 3)),
     type_error(callable, (n(_), 3)), type_error(callable, (n(_), 3))], [type_error(callable, "n"),
     type_error(callable, "n"), type_error(callable, "n"), type_error(callable, "n")],
     [existence_error(procedure, no_such_goal/0), existence_error(procedure, no_such_goal/0),
     existence_error(procedure, no_such_goal/0), existence_error(procedure, no_such_goal/0)],
     [existence_error(procedure, no_such_goal/1), existence_error(procedure, no_such_goal/1),
     existence_error(procedure, no_such_goal/1), existence_error(procedure, no_such_goal/1)],
     [yes, yes, yes, no], [instantiation_error, instantiation_error, instantiation_error,
     instantiation_error]]).
law(( each(L, [findall(x, n(_), a), findall(x, n(_), [a|b]), findall(x, none(_), []),
     ( findall(x, n(_), L), length(L, a) ), ( findall(x, n(_), L), length(L, -1) ),
     ( findall(x, n(_), L), nth0(3, L, _) ), ( findall(x, n(_), L), last(L, y) )], R) ), R,
    [[no, no, _, type_error(integer, a), domain_error(not_less_than_zero, -1), no, no]]).
law(aggregate_all(count, X^n(X), N), N, raises(existence_error(procedure, (^)/2))).

% A cut in a condition, and an outer cut that takes away the rest of the answers
first(X, L) :- ( member(X, L), X > 1 -> true ; X = none ).
any(X, L) :- ( member(X, L), X > 1 *-> true ; X = none ).
upto(X, L) :- member(X, L), ( X >= 2 -> ! ; true ).
law(( each(L, [findall(X, first(X, [1, 2, 3]), L), findall(X, any(X, [1, 2, 3]), L),
     findall(X, any(X, [1]), L), findall(X, upto(X, [1, 2, 3]), L),
     findall(X-Y, ( n(X), upto(Y, [1, 2, 3]) ), L), findall(X-Y, ( n(X), once(( n(Y), Y > 1 )) ), L),
     findall(X, ( n(X), \+ X = 2 ), L), findall(X, ( n(X), ( X < 2, ! ; true ) ), L)], R) ), R,
    [[[2], [2, 3], [none], [1, 2], [1-1, 1-2, 2-1, 2-2, 3-1, 3-2], [1-2, 2-2, 3-2], [1, 3], [1]]]).
law(noted(( n(X), note(X), aggregate_all(count, n(_), N), N =:= 3, ! ), O, L), O-X-L, [yes-1-[1]]).
law(noted(( ( n(X), aggregate_all(count, ( n(Y), note(X-Y), Y > X ), 1) -> true ; X = none ) ), O,
    L), O-X-L, [yes-2-[1-1, 1-2, 1-3, 2-1, 2-2, 2-3]]).
% The sum is taken from the left, beginning with 0. A float among the answers makes the
% rest of the sum a float, a rational that comes to an integer is one, and no integer is
% too large.
law(( member(L, [[1, 2.5], [2.5, 1], [1, 2, 0.0], [1.0e16, 1.0, -1.0e16], [1.0e16, -1.0e16, 1.0],
     [9007199254740992, 1, 0.5], [0.5, 9007199254740992, 1], [1, 1, 1.0e16, -1.0e16],
     [1.0e16, 1, 1, -1.0e16]]), each(S, [aggregate_all(sum(X), member(X, L), S),
     ( findall(X, member(X, L), M), sum_list(M, S) ), aggregate_all(r(sum(X)), member(X, L), r(S))],
     R) ), L-R,
    [[1, 2.5]-[3.5, 3.5, 3.5], [2.5, 1]-[3.5, 3.5, 3.5], [1, 2, 0.0]-[3.0, 3.0, 3.0],
     [1.0e+16, 1.0, -1.0e+16]-[0.0, 0.0, 0.0], [1.0e+16, -1.0e+16, 1.0]-[1.0, 1.0, 1.0],
     [9007199254740992, 1, 0.5]-[9007199254740992.0, 9007199254740992.0, 9007199254740992.0],
     [0.5, 9007199254740992, 1]-[9007199254740992.0, 9007199254740992.0, 9007199254740992.0],
     [1, 1, 1.0e+16, -1.0e+16]-[2.0, 2.0, 2.0], [1.0e+16, 1, 1, -1.0e+16]-[0.0, 0.0, 0.0]]).
law(( member(L, [[1r3, 1r3, 1r3], [1r3, 2], [1r2, 1r2, 0.5], [0.1, 1r10, -0.1], [1r3, -1r3]]),
     each(S, [aggregate_all(sum(X), member(X, L), S), sum_list(L, S)], R) ), L-R,
    [[1r3, 1r3, 1r3]-[1, 1], [1r3, 2]-[7r3, 7r3], [1r2, 1r2, 0.5]-[1.5, 1.5],
     [0.1, 1r10, -0.1]-[0.1, 0.1], [1r3, -1r3]-[0, 0]]).
law(( member(L, [[9223372036854775807, 1], [-9223372036854775808, -1], [9223372036854775807, 1, -1],
     [9223372036854775808, -9223372036854775808], [18446744073709551616, 1.0],
     [4611686018427387904, 4611686018427387904], [1 << 64, 1]]),
     each(S, [aggregate_all(sum(X), member(X, L), S), sum_list(L, S)], R) ), L-R,
    [[9223372036854775807, 1]-[9223372036854775808, 9223372036854775808],
     [-9223372036854775808, -1]-[-9223372036854775809, -9223372036854775809],
     [9223372036854775807, 1, -1]-[9223372036854775807, 9223372036854775807],
     [9223372036854775808, -9223372036854775808]-[0, 0],
     [18446744073709551616, 1.0]-[18446744073709552000.0, 18446744073709552000.0],
     [4611686018427387904, 4611686018427387904]-[9223372036854775808, 9223372036854775808],
     [1<<64, 1]-[18446744073709551617, 18446744073709551617]]).
law(aggregate_all(sum(X ** 20), member(X, [10, 11]), S), S, [772749994932560009201]).
law(aggregate_all(r(max(X), min(X), sum(X)), member(X, [9223372036854775808, -9223372036854775809, 7]),
    R), R, [r(9223372036854775808, -9223372036854775809, 6)]).
law(( aggregate_all(sum(1 << X), between(0, 70, X), S), S =:= (1 << 71) - 1 ), S,
    [2361183241434822606847]).

% Nothing to go through, in every form
law(( member(T, [count, sum(_), max(_), min(_), max(_, _), min(_, _), bag(_), set(_), r(count),
     r(sum(_), bag(_)), r(count, max(_)), r(set(_), min(_, _))]), each(R-A,
     [aggregate_all(T, none(_), R), aggregate_all(T, x, none(_), R), aggregate(T, none(_), R),
     aggregate(T, x, none(_), R)], A) ), T-A,
    [count-[0-_, 0-_, no, no], sum(_)-[0-_, 0-_, no, no], max(_)-[no, no, no, no],
     min(_)-[no, no, no, no], max(_, _)-[no, no, no, no], min(_, _)-[no, no, no, no],
     bag(_)-[[]-_, []-_, no, no], set(_)-[[]-_, []-_, no, no], r(count)-[r(0)-_, r(0)-_, no, no],
     r(sum(_), bag(_))-[r(0, [])-_, r(0, [])-_, no, no], r(count, max(_))-[no, no, no, no],
     r(set(_), min(_, _))-[no, no, no, no]]).
law(( findall(X, none(X), L), each(R, [length(L, R), sum_list(L, R), max_list(L, R), min_list(L, R),
     max_member(R, L), min_member(R, L), last(L, R), nth0(0, L, R), foldl(sums, L, 5, R), msort(L, R),
     sort(0, @>=, L, R), list_to_set(L, R), reverse(L, R), pairs_values(L, R), atomic_list_concat(L, R),
     max_assoc(t, _, R), member(R, L)], A) ), A,
    [[0, 0, no, no, no, no, no, no, 5, [], [], [], [], [], '', no, no]]).
law(noted(( forall(none(X), note(X)), aggregate_all(count, ( none(X), note(X) ), 0),
    findall(X, ( note(before), none(X) ), []) ), O, L), O-L, [yes-[before]]).

% What a goal writes and what it leaves in global variables, answer by answer
law(( with_output_to(string(T), ( aggregate_all(count, ( n(X), write(X) ), N), write(=),
     write(N) )) ), T, ["123=3"]).
law(( with_output_to(string(T), ( forall(n(X), ( write(X), write(' ') )),
     findall(X, ( n(X), write(X), X > 1 ), L), aggregate_all(max(X), ( n(X), print(X) ), M) )) ), T-L-M,
    ["1 2 3 123123"-[2, 3]-3]).
law(( nb_setval(folds_v, start), aggregate_all(count,
     ( n(X), nb_getval(folds_v, V), note(V), nb_setval(folds_v, X) ), N), nb_getval(folds_v, W),
     findall(Y, retract(noted(Y)), L) ), N-W-L, [3-3-[start, 1, 2]]).
law(( nb_setval(folds_v, 0),
     catch(aggregate_all(sum(X), ( n(X), nb_setval(folds_v, X), X >= 2, throw(stop) ), _), stop, true),
     nb_getval(folds_v, W) ), W, [2]).
law(( T = t(0), aggregate_all(count, ( n(X), arg(1, T, O), P is O + X, nb_setarg(1, T, P) ), N) ), N-T,
    [3-t(6)]).
law(( T = t(0), aggregate_all(count, ( n(X), setarg(1, T, X) ), N) ), N-T, [3-t(0)]).

% The result that is known beforehand is only compared. The goal runs to its end.
law(( member(N, [3, 2, 0, -1, 3.0, 1r3, a, "3", [], f(x)]),
     noted(aggregate_all(count, ( n(X), note(X) ), N), O, L) ), N-O-L,
    [3-yes-[1, 2, 3], 2-no-[1, 2, 3], 0-no-[1, 2, 3], -1-no-[1, 2, 3], 3.0-no-[1, 2, 3],
     1r3-no-[1, 2, 3], a-no-[1, 2, 3], "3"-no-[1, 2, 3], []-no-[1, 2, 3], f(x)-no-[1, 2, 3]]).
law(( member(S, [6, 6.0, 5, 3 + 3, x]),
     noted(aggregate_all(sum(X), ( n(X), note(X) ), S), O, L) ), S-O-L,
    [6-yes-[1, 2, 3], 6.0-no-[1, 2, 3], 5-no-[1, 2, 3], 3+3-no-[1, 2, 3], x-no-[1, 2, 3]]).
law(( member(M, [3, 3.0, 2, max(3, _)]),
     noted(aggregate_all(max(X), ( n(X), note(X) ), M), O, L) ), M-O-L,
    [3-yes-[1, 2, 3], 3.0-no-[1, 2, 3], 2-no-[1, 2, 3], max(3, _)-no-[1, 2, 3]]).
law(( member(M, [max(3, _), max(3, c), max(_, b), max(2, _), min(_, _), 3]),
     noted(aggregate_all(max(X, W), ( pair(W, X), note(W) ), M), O, L) ), M-O-L,
    [max(3, b)-yes-[a, b, c, d], max(3, c)-no-[a, b, c, d], max(3, b)-yes-[a, b, c, d],
     max(2, _)-no-[a, b, c, d], min(_, _)-no-[a, b, c, d], 3-no-[a, b, c, d]]).

% Variables with attributes in the template, and as answers
frozen_goals(V, Gs) :- copy_term(V, _, Gs).
law(( freeze(V, note(a)), findall(V-X, n(X), [A-_, B-_|_]), A \== B, A \== V, frozen_goals(A-B, Gs),
     length(Gs, N) ), N, [2]).
law(( freeze(V, note(bound(V))), retractall(noted(_)), aggregate_all(bag(V), n(_), [A|_]), A = 1,
     findall(X, noted(X), L), V \== A ), L, [[bound(1)]]).
law(( dif(V, 1), aggregate_all(bag(V-X), member(X, [1, 2]), [A-_, B-_]), ( A = 1 -> R = yes ; R = no ),
     B = 2 ), R-B, [no-2]).
law(( dif(V, a), aggregate_all(max(X, V), n(X), max(M, W)), ( W = a -> R = yes ; R = no ) ), M-R,
    [3-no]).
law(( dif(X, Y), aggregate_all(count, ( member(X, [1, 2, 3]), member(Y, [1, 2]) ), N) ), N, [4]).
law(( when(ground(X-Y), note(X-Y)),
     noted(aggregate_all(count, ( member(X, [1, 2]), member(Y, [a, b]) ), N), O, L) ), O-N-L,
    [yes-4-[1-a, 1-b, 2-a, 2-b]]).
law(( put_attr(V, folds, one), aggregate_all(set(V), n(_), S), length(S, N), S = [A|_],
     get_attr(A, folds, T) ), N-T, [3-one]).
folds:attr_unify_hook(_, _).
law(( freeze(X, true), aggregate_all(count, X = 1, N),
     ( frozen(X, G), G \== true -> R = waits ; R = free ) ), N-R, [1-waits]).

law(nth0(I,[a,b,a],a), I, [0,2]).
law(nth1(I,[a,b,a],a), I, [1,3]).
law(nth0(2,List,c), List, [[_,_,c|_]]).
law((nth1(2,[x,Y|_],A), A==Y), yes, [yes]).
law(nth0(0,[b|_],a), no, []).
law(nth0(I,[a,b,a],a,Rest), I-Rest, [0-[b,a],2-[a,b]]).
law(nth1(2,List,b,[a,c]), List, [[a,b,c]]).

:- initialization(( check_laws(folds), halt )).
