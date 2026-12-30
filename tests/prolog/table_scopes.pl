% A clause of a table reads another table that is not complete, or its own one. The goals before
% the read run once, and each answer goes on with what comes behind it, once. That holds whatever
% stands around the read: a catcher, a cleanup, a limit, goals that wait for variables, and
% conditions of answers that are not settled.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(wfs)).
:- discontiguous law/3.

:- dynamic did/1, token/0.
note(X) :- assertz(did(X)).
fresh :- retractall(did(_)), retractall(token), assertz(token), abolish_all_tables.
% What came out, in the standard order, and what was done.
all(G, X, L, Done) :- fresh, findall(X, G, L0), sort(L0, L), findall(D, did(D), Done0), msort(Done0, Done).

:- table unsettled/0.
unsettled :- tnot(unsettled).

/* ----- The goals before the read ----- */

% The first clause can run only once.
:- table plain/1, caught/1, distinct/1, waiting/1, cleaned/1, conditional/1, undefined_first/1, beside/1.
plain(X) :- retract(token), plain(Y), Y < 3, X is Y+1.
plain(0).
caught(X) :- retract(token), catch(( caught(Y), Y < 3, X is Y+1 ), oops, X = oops).
caught(0).
distinct(X) :- retract(token), dif(X, 2), distinct(Y), Y < 4, X is Y+1.
distinct(0).
waiting(X) :- retract(token), freeze(X, note(X)), waiting(Y), Y < 3, X is Y+1.
waiting(0).
cleaned(X) :- retract(token), setup_call_cleanup(note(setup), ( cleaned(Y), Y < 3, X is Y+1 ), note(cleanup)).
cleaned(0).
conditional(X) :- retract(token), tnot(unsettled), conditional(Y), Y < 3, X is Y+1.
conditional(0).
undefined_first(X) :- unsettled, retract(token), undefined_first(Y), Y < 3, X is Y+1.
undefined_first(0).
beside(X) :- retract(token), beside(Y), Y < 3, X is Y+1.
beside(X) :- dif(X, 4), beside(Y), Y > 10, X = far.
beside(0).
law(all(plain(X), X, L, _), L, [[0, 1, 2, 3]]).
law(all(caught(X), X, L, _), L, [[0, 1, 2, 3]]).
law(all(distinct(X), X, L, _), L, [[0, 1]]).
law(all(waiting(X), X, L, D), L-D, [[0, 1, 2, 3]-[1, 2, 3]]).
law(all(cleaned(X), X, L, D), L-D, [[0, 1, 2, 3]-[cleanup, setup]]).
law(all(call_delays(conditional(X), C), X-C, L, _), L,
    [[0-true, 1-conditional(1), 2-conditional(2), 3-conditional(3)]]).
law(all(call_delays(undefined_first(X), C), X-C, L, _), L,
    [[0-true, 1-undefined_first(1), 2-undefined_first(2), 3-undefined_first(3)]]).
law(all(beside(X), X, L, _), L, [[0, 1, 2, 3]]).

% Through other tables, through other predicates and from a transparent one.
:- table first/1, second/1, third/1, through/1, transparent/1.
first(X) :- note(first), second(Y), Y < 5, X is Y+1.
first(0).
second(X) :- note(second), third(X).
third(X) :- note(third), first(Y), Y < 5, X is Y+1.
third(1).
through(X) :- note(before), helper(Y), Y < 3, X is Y+1.
through(0).
helper(X) :- through(X), note(after(X)).
:- module_transparent from_there/1.
from_there(X) :- transparent(X), context_module(M), ( M == user -> true ; throw(wrong_context(M)) ).
transparent(X) :- note(before), from_there(Y), Y < 3, X is Y+1.
transparent(0).
law(all(first(X), X, L, D), L-D, [[0, 2, 4]-[first, second, third]]).
law(all(third(X), X, L, D), L-D, [[1, 3, 5]-[first, second, third]]).
law(all(through(X), X, L, D), L-D, [[0, 1, 2, 3]-[before, after(0), after(1), after(2), after(3)]]).
law(all(transparent(X), X, L, D), L-D, [[0, 1, 2, 3]-[before]]).

% Tables that select an output.
:- table shortest(_, _, min), longest(_, _, max), cheapest(_, _, lattice(least/3)), smallest(_, _, po(<)),
         kinds(_, _, last), both(_, _, min, max).
least(A, B, C) :- C is min(A, B).
edge(a, b, 1).
edge(b, c, 1).
edge(a, c, 5).
edge(c, d, 1).
edge(d, a, 1).
edge(b, d, 9).
shortest(X, Y, D) :- edge(X, Y, D).
shortest(X, Y, D) :- retract(token), shortest(X, Z, D0), edge(Z, Y, D1), D is D0+D1.
longest(X, Y, D) :- edge(X, Y, D).
longest(X, Y, D) :- retract(token), longest(X, Z, D0), D0 < 20, edge(Z, Y, D1), D is min(20, D0+D1).
cheapest(X, Y, D) :- edge(X, Y, D).
cheapest(X, Y, D) :- retract(token), cheapest(X, Z, D0), edge(Z, Y, D1), D is D0+D1.
smallest(X, Y, D) :- edge(X, Y, D).
smallest(X, Y, D) :- retract(token), smallest(X, Z, D0), edge(Z, Y, D1), D is D0+D1.
kinds(X, Y, k) :- edge(X, Y, _).
kinds(X, Y, k) :- retract(token), kinds(X, Z, _), edge(Z, Y, _).
both(X, Y, D, D) :- edge(X, Y, D).
both(X, Y, D, E) :- retract(token), both(X, Z, D0, E0), E0 < 20, edge(Z, Y, D1), D is D0+D1, E is min(20, E0+D1).
law(all(shortest(a, Y, D), Y-D, L, _), L, [[a-4, b-1, c-2, d-3]]).
law(all(longest(a, Y, D), Y-D, L, _), L, [[a-11, b-12, c-16, d-20]]).
law(all(cheapest(a, Y, D), Y-D, L, _), L, [[a-4, b-1, c-2, d-3]]).
law(all(smallest(a, Y, D), Y-D, L, _), L, [[a-4, b-1, c-2, d-3]]).
law(all(kinds(a, Y, D), Y-D, L, _), L, [[a-k, b-k, c-k, d-k]]).
law(all(both(a, Y, D, _), Y-D, L, _), L, [[a-4, b-1, c-2, d-3]]).

/* ----- Catchers ----- */

% The recovery has the bindings of the entry, although the read has kept the later ones.
% SWI-Prolog 10.1.21 gives Z = 1, P = f(1), A = B, a closed list and out(1, 2, 3) here.
:- table undone/1, pair/1, inside/1, open_list/1, deep/1, ball/2, twice/1.
undone(X) :- note(before), catch(( Z = 1, undone(Y), integer(Y), Y >= 0, throw(oops(Z)) ), oops(_),
                                  ( var(Z) -> X = free ; X = bound )).
undone(0).
pair(X) :- catch(( A = B, pair(Y), integer(Y), throw(e(A, B)) ), e(P, Q),
                 ( P == Q -> ( A == B -> X = same ; X = different ) ; X = wrong_ball )).
pair(1).
inside(X) :- P = f(Q), catch(( Q = 1, inside(Y), integer(Y), Y < 3, ( Y =:= 2 -> throw(e) ; true ), X is Y+Q ), e,
                             ( var(Q) -> X = P ; X = bound )).
inside(1).
open_list(X) :- length(L, 500), catch(( maplist(=(z), L), open_list(Y), Y == 0, throw(e) ), e,
                                      ( maplist(var, L) -> X = open ; X = closed )).
open_list(0).
deep(X) :-
    catch(( A = 1, catch(( B = 2, catch(( C = 3, deep(Y), integer(Y), throw(k(Y)) ), k(0), X0 = in(A, B, C)) ),
                         k(1), X0 = middle(A, B, C)) ), k(2), X0 = out(A, B, C)),
    shown(X0, X).
deep(0).
deep(1).
deep(2).
shown(T, S) :- T =.. [N|As], maplist([A, B]>>( var(A) -> B = free ; B = A ), As, Bs), S =.. [N|Bs].
ball(X, W) :- catch(( ball(Y, _), integer(Y), throw(ball(Y, V, V)) ), ball(N, I, J), ( I = here, J == here, X = got(N), W = I )).
ball(1, none).
twice(X) :- catch(( twice(Y), twice(Z), Y =:= Z, Y < 3, X is Y+1 ), _, fail).
twice(0).
law(all(undone(X), X, L, D), L-D, [[0, free]-[before]]).
law(all(pair(X), X, L, _), L, [[1, different]]).
law(( all(inside(X), X, L, _), L = [1, 2, F], F = f(Q), var(Q) ), x, [x]).
law(all(open_list(X), X, L, _), L, [[0, open]]).
law(all(deep(X), X, L, _), L, [[0, 1, 2, in(1, 2, free), middle(1, free, free), out(free, free, free)]]).
law(all(ball(X, W), X-W, L, _), L, [[1-none, got(1)-here]]).
law(all(twice(X), X, L, _), L, [[0, 1, 2, 3]]).

% An exception that nobody in the clause catches ends the table.
:- table thrown/1.
thrown(X) :- thrown(Y), ( Y =:= 2 -> throw(done) ; X is Y+1 ).
thrown(0).
law(thrown(_), x, throws(done)).
law(( catch(thrown(_), _, true), \+ current_table(thrown(_), _) ), x, [x]).

/* ----- Limits ----- */

% Each answer has the whole allowance. One that exceeds it is told so, with the bindings of the
% entry. SWI-Prolog 10.1.21 loses that answer.
:- table within_depth/2, within_inferences/1, over_depth/2, over_inferences/1.
within_depth(X, R) :- note(before), call_with_depth_limit(( within_depth(Y, _), Y < 3, X is Y+1 ), 1000, R0),
                      ( integer(R0) -> R = within ; R = R0 ).
within_depth(0, start).
within_inferences(X) :- note(before), call_with_inference_limit(( within_inferences(Y), Y < 3, X is Y+1 ), 10000, R),
                        R \== inference_limit_exceeded.
within_inferences(0).
nested(0) :- !.
nested(N) :- M is N-1, nested(M), true.
over_depth(X, R) :- note(before),
    call_with_depth_limit(( Z = 1, over_depth(Y, _), integer(Y), Y < 2, ( Y =:= 1 -> nested(100) ; true ), X is Y+1 ), 20, R0),
    ( integer(R0) -> R = within ; X = over, ( var(Z) -> R = R0 ; R = bound ) ).
over_depth(0, start).
over_inferences(X) :- note(before),
    call_with_inference_limit(( over_inferences(Y), integer(Y), Y < 2, ( Y =:= 1 -> nested(20000) ; true ), X is Y+1 ), 5000, R),
    ( R == inference_limit_exceeded -> X = over ; true ).
over_inferences(0).
law(all(within_depth(X, R), X-R, L, D), L-D, [[0-start, 1-within, 2-within, 3-within]-[before]]).
law(all(within_inferences(X), X, L, D), L-D, [[0, 1, 2, 3]-[before]]).
law(all(over_depth(X, R), X-R, L, D), L-D, [[0-start, 1-within, over-depth_limit_exceeded]-[before]]).
law(all(over_inferences(X), X, L, D), L-D, [[0, 1, over]-[before]]).

/* ----- Cuts ----- */

% A cut behind the read would commit to one of the answers known so far. That is an error whatever
% the order of the clauses, once the cut is reached. A cut that only concerns goals behind the read
% is none, and neither is one before it. SWI-Prolog 10.1.21 goes on as if the first ones were not there.
:- table cut_first/1, cut_last/1, cut_if/1, cut_in_helper/1, cut_within/1, cut_before/1, never_cut/1.
cut_first(N) :- cut_first(M), M < 3, !, N is M+1.
cut_first(0).
cut_last(0).
cut_last(N) :- cut_last(M), M < 3, !, N is M+1.
cut_if(0).
cut_if(N) :- cut_if(M), ( M >= 2 -> ! ; true ), M < 3, N is M+1.
cut_in_helper(0).
cut_in_helper(N) :- commits(M), M < 3, N is M+1.
commits(M) :- cut_in_helper(M), !.
cut_within(0).
cut_within(N) :- cut_within(M), call(!), ( ( !, M < 3 ) -> true ; fail ), once(member(_, [a, b])), N is M+1.
cut_before(N) :- ( N = 9 ; N = 8 ), !.
cut_before(N) :- cut_before(M), M < 3, N is M+1.
never_cut(0).
never_cut(N) :- never_cut(M), ( M > 5 -> ! ; true ), M < 3, N is M+1.
law(cut_first(_), x, raises(permission_error(cut, incomplete_table, cut_first/1))).
law(cut_last(_), x, raises(permission_error(cut, incomplete_table, cut_last/1))).
law(cut_if(_), x, raises(permission_error(cut, incomplete_table, cut_if/1))).
law(cut_in_helper(_), x, raises(permission_error(cut, incomplete_table, cut_in_helper/1))).
law(all(cut_within(X), X, L, _), L, [[0, 1, 2, 3]]).
law(all(cut_before(X), X, L, _), L, [[9]]).
law(all(never_cut(X), X, L, _), L, [[0, 1, 2, 3]]).

:- initialization(( check_laws(table_scopes), halt )).
