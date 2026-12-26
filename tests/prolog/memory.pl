% Long computations that keep little data while something waits: a caller,
% a handler, a collection, an alternative, a cursor, an open goal. Their
% peak memory must not depend on N. The predicates of the last section keep
% data in proportion to N. Each succeeds only with the right answer.
% memory.py runs them and lists them again.

:- dynamic(item/1).
:- dynamic(turn/1).
:- dynamic(pair/2).

pick(1). pick(2). pick(3).
pair(a, 1). pair(b, 2). pair(a, 3). pair(b, 4).
fact(1, a, x). fact(2, b, y). fact(3, c, z).
use(X) :- nonvar(X).
same(X, X).

% Every turn drops the list built by the one before.
churn(0, _) :- !.
churn(N, _) :- M is N - 1, churn(M, [M, M, M, M, M, M, M, M]).
churn(N) :- churn(N, []).

% The list is garbage unless somebody waits for its first cell.
grow(0, []) :- !.
grow(N, [N|T]) :- M is N - 1, grow(M, T).

list(0, []) :- !.
list(N, [N|T]) :- M is N - 1, list(M, T).
len([], 0).
len([_|T], N) :- len(T, M), N is M + 1.
unknown(0, []) :- !.
unknown(N, [_|T]) :- M is N - 1, unknown(M, T).
last([X], X) :- !.
last([_|T], X) :- last(T, X).

% --- a caller, a handler, a collection, a condition ------------------------

tail(N) :- churn(N).
waiting(N) :- churn(N, X), use(N), var(X).

in_catch(N) :- catch(churn(N), _, fail).
in_three_catches(N) :- catch(catch(catch(churn(N), a, fail), b, fail), c, fail).
bound_in_catch(N) :-
    catch((X = f(Y), Y = g(N), churn(N)), ball(X), true), X == f(g(N)).
thrown_term(N) :-
    catch((X = [N|Y], churn(N), throw(ball(X, Y))), ball([K|Z], W), true),
    var(X), var(Y), K == N, Z == W.
% The ball takes back a result that the protected goal has already given.
result_thrown(N) :- catch(result(N, X), out(K), true), var(X), !, X = f(K), X == f(N).
result(_, 1).
result(N, X) :- churn(N), X = 2.
result(N, _) :- churn(N), throw(out(N)).
% The same with built-in operations alone, which give their results directly.
result_undone(N) :- functor(T, f, 20000), result_undone(N, T, K), K == N, use(T).
result_undone(N, T, X) :-
    catch(( K is N + 1, copy_term(T, A), copy_term(A, B), copy_term(B, C), copy_term(C, D),
            copy_term(D, E), K > N, throw(out(N, E)) ), out(M, _), true),
    churn(N), var(K), var(A), K @< A, K = M, X = K.
thrown_outward(N) :-
    catch((catch((X = 1, churn(N), throw(outer)), inner, true), X = 2), outer, X = 3), X == 3.

in_findall(N) :- findall(X, (churn(N), pick(X)), L), L == [1, 2, 3].
in_each_proof(N) :- findall(X, (pick(X), churn(N)), L), L == [1, 2, 3].
in_bagof(N) :- bagof(X, Y^(pair(Y, X), churn(N)), L), L == [1, 2, 3, 4].
between_groups(N) :- bagof(X, pair(K, X), L), churn(N), K == b, !, L == [2, 4].
% Binding one variable of a key does not move the other one in the next group.
between_open_groups(N) :-
    findall(O, ( bagof(X, open_key(X, K, _), _), keys(K, O), arg(1, K, a), churn(N), use(K) ), L),
    L == [<, <, <].
open_key(1, f(_, _), 1). open_key(2, f(_, _), 2). open_key(3, f(_, _), 3).
keys(f(A, B), O) :- compare(O, A, B).
in_setof(N) :- setof(X-Y, (pair(Y, X), churn(N)), L), L == [1-a, 2-b, 3-a, 4-b].

in_negation(N) :- \+ (churn(N), fail), \+ \+ churn(N).
in_condition(N) :- ( churn(N) -> true ; fail ), ( \+ churn(N) -> fail ; true ).
in_disjunction(N) :- ( churn(N), fail ; churn(N) ).
in_once(N) :- once((pick(X), churn(N), X > 1)), X == 2.

% --- alternatives and cursors ----------------------------------------------

below_one(N) :- pick(X), churn(N), X == 3, !.
below_many(N) :- alternatives_open(300, L), churn(N), !, len(L, 300).
below_clause(N) :- clause(pair(K, X), true), churn(N), X == 3, !, K == a.
below_sub_atom(N) :- sub_atom(abcd, B, 1, A, S), churn(N), S == c, !, B == 2, A == 1.
below_atom_concat(N) :- atom_concat(X, Y, abcd), churn(N), X == ab, !, Y == cd.
below_current_op(N) :- current_op(P, T, -), churn(N), P-T == 500-yfx, !.
below_retract(N) :-
    retractall(item(_)), assertz(item(1)), assertz(item(2)), assertz(item(3)),
    retract(item(X)), churn(N), X == 2, !, findall(Y, item(Y), L), L == [3].
below_fact(N) :- fact(A, B, C), churn(N), C == z, !, A-B == 3-c.

alternatives_open(0, []) :- !.
alternatives_open(N, [X|L]) :- pick(X), M is N - 1, alternatives_open(M, L).

% --- a variable that has two values, or that nobody reads ------------------

% The next proof of pick/1 sees X and T unbound, the goals below them bound.
two_values(N) :- pick(P), X = [P|T], churn(N), T = [], X == [3], !.
two_nested(N) :-
    pick(P), X = f(Y, Z), pick(Q), Y = g(Z, P), churn(N), Z = Q, X == f(g(3, 2), 3), !.
% Every alternative sees its own part of one list.
own_parts(N) :- parts_open(300, L), churn(N), !, last(L, 1).
parts_open(0, []) :- !.
parts_open(N, [N|T]) :- pick(_), M is N - 1, parts_open(M, T).
% Values that share one open list, below one alternative and below many.
shared_part(N) :-
    unknown(100, Vs), unknown(100, S),
    findall(x, ( bind(Vs, S), churn(N), \+ (list_member(V, Vs), var(V))
               ; \+ (list_member(V, Vs), nonvar(V)) ), L), L == [x, x].
shared_by_many(N) :-
    unknown(1000, Vs), unknown(1000, S), M is N // 4,
    findall(x, ( bind(Vs, S), churn(M), \+ (list_member(V, Vs), var(V))
               ; \+ (list_member(V, Vs), nonvar(V)) ), L), L == [x, x].
bind([], _).
bind([V|Vs], S) :- V = f(S), bind(Vs, S).
list_member(X, [X|_]).
list_member(X, [_|T]) :- list_member(X, T).

% The alternative sees the list unbound, and nobody who sees it reads it.
unread(N) :- pick(P), grow(N, _), P == 3, !.
unread_in_catch(N) :- catch(grow(N, _), _, fail).
unread_in_findall(N) :- findall(P, (pick(P), grow(N, _)), L), L == [1, 2, 3].
unread_slot(N) :- L = [N|T], use(L), pick(P), grow(N, T), P == 3, !.
unread_failure(N) :- ( grow(N, X), N < 0, fail ; true ), var(X).
% Below every list a goal waits, and nobody reads the list any more.
unread_below(N) :- S is N // 1000, holds(1000, S), holds(1000, S), holds(1000, S).
holds(0, _) :- !.
holds(N, S) :- down(S, [], L), len(L, S), M is N - 1, holds(M, S), use(M).
down(0, L, L) :- !.
down(N, A, L) :- M is N - 1, down(M, [N|A], L).
% A small term in which every part is there twice: a walk comes by about N places.
shared_walk(N) :- D is truncate(log(N) / log(2)), doubled(D, T), walk(T), walk(T), walk(T).
doubled(0, a) :- !.
doubled(N, f(T, T)) :- M is N - 1, doubled(M, T).
walk(a).
walk(f(A, B)) :- walk(A), walk(B).
% A new name for one variable in every turn, bound in either direction.
renamed_newer(N) :- pick(P), newer(N, _), P == 3, !.
renamed_older(N) :- pick(P), older(N, _), P == 3, !.
newer(0, _) :- !.
newer(N, X) :- same(f(Y), f(X)), M is N - 1, newer(M, Y).
older(0, _) :- !.
older(N, X) :- same(f(X), f(Y)), M is N - 1, older(M, Y).

% The variables keep their standard order.
ordered(N) :-
    pick(P), Q = f(A, B, C, D), sort([D, C, B, A], L), churn(N), sort([C, A, D, B], K),
    P == 3, !, L == K, Q = f(_, _, _, _).
% Z is as old as A, and C lends its age to Y or the other way round.
older_name(N) :-
    Q = f(A, B, C, D), use(Q), same(f(A, Y), f(Z, C)), churn(N),
    compare(O, Z, B), compare(K, Y, D), O-K == (<)-(<).
older_name_below(N) :-
    Q = f(A, B, C, D), use(Q), pick(P), same(f(A, Y), f(Z, C)), churn(N),
    compare(O, Z, B), compare(K, Y, D), P == 3, !, O-K == (<)-(<).
older_name_in_branch(N) :-
    Q = f(A, B, C, D), use(Q),
    findall(O-K, ( ( same(f(A, Y), f(Z, C)), churn(N) ; true ),
                   compare(O, Z, B), compare(K, Y, D) ), L), L == [(<)-(<), (>)-(>)].
older_name_twice(N) :-
    Q = f(A, B, C, D), use(Q),
    findall(O-K, ( ( same(f(A, U), f(V, C)), ( same(f(V, Y), f(Z, U)), churn(N) ; true ) ; true ),
                   compare(O, Z, B), compare(K, Y, D) ), L), L == [(<)-(<), (>)-(>), (>)-(>)].
% The older name is read by the other branch only.
older_name_elsewhere(N) :-
    Q = f(A, B, C, D), use(Q),
    findall(O-K, ( same(f(A, Y), f(Z, C)), churn(N), compare(O, Z, B), compare(K, Y, D)
                 ; compare(O, B, A), compare(K, C, D) ), L), L == [(<)-(<), (>)-(<)].
% A retry makes the variables of its call again, younger than any other.
ordered_again(N) :-
    compare(_, _, _), findall(O, again(N, _, O), L), L == [o(>, <, >), o(>, <, >), o(>, <, >)].
again(N, V, o(A, B, C)) :-
    given(X, Y), compare(A, Y, X), compare(B, V, X), churn(N), compare(C, Y, X).
given(1, 2).
given(_, _).
given(_, _).
% The head of that clause makes older ones, which stay.
ordered_head(N) :- findall(y, head(N, _, _), [y, y, y]).
head(N, h(A, B), C) :- pick(_), A @< B, C @< A, churn(N).
% Or it joins an older variable to one of its own. After several retries a
% mark lists the variables, and all of them.
joined_head(N) :- V @< M, retried(V, M), joins(V, M), churn(N), retried(V, M), joins(V, M).
retried(V, M) :- pick(_), V @< M, fail.
retried(_, _).
joins(V, M) :- findall(y, join(U, h(V, _), U, V, M), [y, y, y]).
join(h(_, _), T, T, V, M) :- pick(_), V @< M.
% Every turn compares a new variable with the one before.
compared(N) :- compared(N, _).
compared(0, _) :- !.
compared(N, X) :- same(f(Y), f(_)), compare(O, X, Y), O \== (=), M is N - 1, compared(M, Y).
compared_apart(0) :- !.
compared_apart(N) :-
    same(f(X, Y), f(_, _)), compare(O, X, Y), O \== (=), M is N - 1, compared_apart(M).

% --- cyclic terms ------------------------------------------------------------

cyclic(N) :- X = f(X, N), churn(N), X = f(Y, K), X == Y, K == N.
cyclic_two_values(N) :-
    pick(P), X = f(Y, P), Y = g(X), churn(N), X = f(g(Z), Q), Z == X, Q == 3, !.
% A cycle around a variable that is bound later.
cyclic_open(N) :- X = f(X, Y), churn(N), Y = N, X = f(_, Z), Z == N.
cyclic_open_below(N) :- pick(P), X = f(X, Y), churn(N), Y = P, X = f(_, Z), Z == 3, !.
% Where a cycle closes decides which variable is found first.
cyclic_ring(N) :-
    X = f(Y, A), Y = g(X, B), churn(N),
    term_variables(X, L), term_variables(Y, K), L-K == [B, A]-[A, B].
cyclic_ring_below(N) :-
    pick(P), X = f(Y, A), Y = g(X, B), churn(N), P == 3,
    term_variables(X, L), term_variables(Y, K), L-K == [B, A]-[A, B], !.
cyclic_thrown(N) :-
    catch((X = f(X), churn(N), throw(ball(X))), ball(Y), true), var(X), Y = f(Z), Z == Y.
cycles(N) :- pick(P), rings(N), P == 3, !.
rings(0) :- !.
rings(N) :- X = f(X, Y), Y = g(X, N), M is N - 1, rings(M).

% --- open goals ----------------------------------------------------------------

open_goal(N) :- G = (churn(N), X = N, use(X)), call(G), X == N.
open_variable(N) :- H = use(N), G = (churn(N), H), call(G).
open_later(N) :- call((churn(N), G = use(N), call(G))).
open_in_catch(N) :- G = (churn(N), X = N), catch(call((G, use(X))), _, fail), X == N.
open_cut(N) :- G = (pick(X), churn(N), !), \+ (call(G), X > 1).
% A variable goal keeps the cut it is bound to later for itself.
open_cut_bound(N) :- G = (H = !, pick(X), churn(N), H), call(G), X == 3, !.

% --- effects in every turn -------------------------------------------------------

throws(N) :- turns(N), use(N).
turns(0) :- !.
turns(N) :- catch(throw(ball(N, [N, N, N, N])), ball(K, _), true), K == N,
    M is N - 1, turns(M).
collections(0) :- !.
collections(N) :-
    findall(X-N, pick(X), L), L = [1-N, 2-N, 3-N], M is N - 1, collections(M).
updates(0) :- !.
updates(N) :- assertz(item(f(N, [N, N, N, N]))), retract(item(f(N, _))),
    M is N - 1, updates(M).
updates_below(N) :- pick(P), updates(N), P == 3, !.
% The older alternative still reads clauses that the newer one does not.
updates_below_two(N) :-
    retractall(item(_)), assertz(item(1)), assertz(item(2)),
    findall(X-P, ( item(X), pick(P), updates(N) ), L), L == [1-1, 1-2, 1-3, 2-1, 2-2, 2-3].
% The clauses that a call still has to try have been replaced many times.
updates_below_call(N) :-
    retractall(item(_)), updates(1000), assertz(item(1)), assertz(item(2)),
    findall(X, ( item(X), updates(N) ), L), L == [1, 2],
    findall(X, item_first(N, X), K), K == [1, 2].
item_first(N, X) :- item(X), updates(N).
updates_in_catch(N) :- catch(updates(N), _, fail).
updates_failing(N) :-
    retractall(item(_)), assertz(item(N)),
    \+ ( times(N), retract(item(K)), J is K - 1, assertz(item(J)), fail ), item(I), I == 0.
% A few clauses that are removed can hold more than many small ones.
updates_large(N) :- M is N // 1000, list(10000, L), larger(M, L).
larger(0, _) :- !.
larger(N, L) :- assertz(item(L)), retract(item(_)), M is N - 1, larger(M, L).
% The predicate that loops changes in every turn.
changing(N) :-
    retractall(turn(_)),
    assertz((turn(0) :- !)),
    assertz((turn(K) :- assertz(turn(new)), retract(turn(new)), J is K - 1, turn(J))),
    turn(N), use(N).

% --- data in proportion to N --------------------------------------------------------

recursion(N) :- list(N, L), len(L, K), K == N.
recursion_in_catch(N) :- catch((list(N, L), len(L, K)), _, fail), K == N.
recursion_below(N) :- pick(P), list(N, L), len(L, K), K == N, P == 2, !.
output(N) :- squares(N, L), squares(N, K), L == K.
squares(0, []) :- !.
squares(N, [S|T]) :- S is N * N, M is N - 1, squares(M, T).
alternatives(N) :- alternatives_open(N, L), !, len(L, K), K == N.
handlers(N) :- handlers(N, K), K == N.
handlers(0, 0) :- !.
handlers(N, K) :- M is N - 1, catch(handlers(M, J), never(N), true), K is J + 1.
open_collections(N) :- open_collections(N, K), K == N.
open_collections(0, 0) :- !.
open_collections(N, K) :-
    M is N - 1, findall(J, open_collections(M, J), [J]), K is J + 1.
updates_below_many(N) :- alternatives_open(N, L), updates(N), !, len(L, K), K == N.

% The order of two variables, or their names, asked for again after each of
% N retries: at the end of a recursion, in N alternatives, in N handlers.
compared_in_loop(N) :- compared_in_loop(N, N, _, _).
compared_in_loop(0, N, X, Y) :- !, \+ ( times(N), X @>= Y ).
compared_in_loop(D, N, X, Y) :- E is D - 1, compared_in_loop(E, N, X, Y), D > E.
compared_at_facts(N) :- numbered(N), compared_at_facts(N, _, _), retractall(item(_)).
compared_at_facts(0, X, Y) :- !, \+ ( item(_), X @>= Y ).
compared_at_facts(N, X, Y) :- M is N - 1, compared_at_facts(M, X, Y), N > M.
numbered(0) :- !.
numbered(N) :- assertz(item(N)), M is N - 1, numbered(M).
printed_in_loop(N) :- printed_in_loop(N, N, _, _).
printed_in_loop(0, N, X, Y) :- !, \+ ( times(N), write(user_error, X-Y), nl(user_error), fail ).
printed_in_loop(D, N, X, Y) :- E is D - 1, printed_in_loop(E, N, X, Y), D > E.
times(_).
times(N) :- N > 1, M is N - 1, times(M).
compared_on_retry(N) :- \+ compared_on_retry(N, _, _).
compared_on_retry(N, X, Y) :- N > 0, M is N - 1, compared_on_retry(M, X, Y).
compared_on_retry(N, X, Y) :- N > 0, X @>= Y.
compared_on_throw(N) :- catch(compared_on_throw(N, _, _), done, true).
compared_on_throw(0, _, _) :- throw(done).
compared_on_throw(N, X, Y) :-
    M is N - 1, catch(compared_on_throw(M, X, Y), B, ( X @< Y, throw(B) )).

% --- what a collection keeps, and what it may read again ---------------------

% The variable that two alternatives see with two values stands inside a term
% that both of them hold.
made(f(_)).
inside(f(Y), Y).
two_deep(N) :- pick(P), made(X), pick(Q), inside(X, Q), churn(N), P == 2, X == f(3), !.

% A state around an open table goes from step to step, and every step reads
% the table.
state_in_catch(N) :-
    unknown(250, T), M is N // 5, catch(steps(M, s(0, T), S), _, fail), S = s(K, _), K == M.
steps(0, S, S) :- !.
steps(N, s(K, T), S) :- M is N - 1, K1 is K + 1, last(T, _), steps(M, s(K1, T), S).

% A step that does not read the table does not pay for its size.
state_handed_on(N) :-
    M is N // 5, unknown(M, T), catch(turns(M, s(0, T), S), _, fail), S = s(K, _), K == M.
turns(0, S, S) :- !.
turns(N, S0, S) :- next_state(S0, S1), M is N - 1, turns(M, S1, S).
next_state(s(K, T), s(K1, T)) :- K1 is K + 1.
