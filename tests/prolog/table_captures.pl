% A clause of a table reads its own table while that grows. The rest of the clause goes on with a
% later answer in a branch of its own. Whatever the scopes around the read have changed since they
% were entered belongs to that branch, and so does the way back: a recovery finds everything as it
% was at the entry of its catcher. SWI-Prolog 10.1.21 keeps the later values there.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(wfs)).
:- discontiguous law/3, p/2.

:- dynamic token/1.
one(N) :- retract(token(N)).
all(N, L) :- retractall(token(_)), assertz(token(N)), abolish_all_tables, findall(X, p(N, X), Xs), msort(Xs, L).
mark:attr_unify_hook(_, _).
other:attr_unify_hook(_, _).
val(X, M, V) :- ( get_attr(X, M, V0) -> V = V0 ; V = none ).
seen(X, V) :- ( var(X) -> V = free ; V = X ).
:- table p/2.

/* ----- Something waits since the entry ----- */

% No answer is lost, whatever has begun to wait for a variable of the clause.
p(dif, X) :- one(dif), catch(( dif(X, 4), p(dif, Y), Y < 3, X is Y+1 ), oops, X = oops).
p(dif, 0).
law(all(dif, L), L, [[0,1,2,3]]).
p(freeze, X) :- one(freeze), catch(( freeze(X, true), p(freeze, Y), Y < 3, X is Y+1 ), oops, X = oops).
p(freeze, 0).
law(all(freeze, L), L, [[0,1,2,3]]).
p(put, X) :- one(put), catch(( put_attr(X, mark, v), p(put, Y), Y < 3, X is Y+1 ), oops, X = oops).
p(put, 0).
law(all(put, L), L, [[0,1,2,3]]).
p(limit, X) :- one(limit), call_with_inference_limit(( dif(X, 4), p(limit, Y), Y < 3, X is Y+1 ), 100000, _).
p(limit, 0).
law(all(limit, L), L, [[0,1,2,3]]).
p(depth, X) :- one(depth), call_with_depth_limit(( dif(X, 4), p(depth, Y), Y < 3, X is Y+1 ), 1000, _).
p(depth, 0).
law(all(depth, L), L, [[0,1,2,3]]).

% A recovery has the attribute of the entry, what follows a normal end the last one.
p(old, X) :- one(old), put_attr(Z, mark, old),
    catch(( put_attr(Z, mark, new), p(old, Y), Y == 0, throw(e) ), e, val(Z, mark, X)).
p(old, 0).
law(all(old, L), L, [[0,old]]).
p(new, X) :- one(new), put_attr(Z, mark, old),
    catch(( put_attr(Z, mark, new), p(new, Y), Y == 0 ), e, true), val(Z, mark, X).
p(new, 0).
law(all(new, L), L, [[0,new]]).
p(plain, X) :- one(plain), catch(( put_attr(Z, mark, new), p(plain, Y), Y == 0, throw(e) ), e, val(Z, mark, X)).
p(plain, 0).
law(all(plain, L), L, [[0,none]]).
p(gone, X) :- one(gone), put_attr(Z, mark, old),
    catch(( del_attr(Z, mark), p(gone, Y), Y == 0, throw(e) ), e, val(Z, mark, X)).
p(gone, 0).
law(all(gone, L), L, [[0,old]]).
p(gone2, X) :- one(gone2), put_attr(Z, mark, old),
    catch(( del_attr(Z, mark), p(gone2, Y), Y == 0 ), e, true), val(Z, mark, X).
p(gone2, 0).
law(all(gone2, L), L, [[0,none]]).
p(two, X) :- one(two), put_attr(Z, mark, 1), put_attr(Z, other, o),
    catch(( put_attr(Z, mark, 2),
            catch(( put_attr(Z, mark, 3), p(two, Y), Y == 0, val(Z, mark, C), throw(in(C)) ),
                  in(C), ( val(Z, mark, B), throw(out(C, B)) )) ),
          out(C, B), ( val(Z, mark, A), val(Z, other, O), X = s(C, B, A, O) )).
p(two, 0).
law(all(two, L), L, [[0,s(3,2,1,o)]]).

% What a value has woken waits again after the way back.
p(woken, X) :- one(woken), freeze(Z, U = ran),
    catch(( Z = 1, p(woken, Y), Y == 0, throw(e(U)) ), e(A), ( seen(U, B), Z = 2, seen(U, C), X = w(A, B, C) )).
p(woken, 0).
law(all(woken, L), L, [[0,w(ran,free,ran)]]).
p(joined, X) :- one(joined), put_attr(A, mark, a), put_attr(B, other, b),
    catch(( A = B, p(joined, Y), Y == 0, throw(e) ), e,
          ( ( A == B -> S = same ; S = apart ), val(A, mark, P), val(B, other, Q), X = j(S, P, Q) )).
p(joined, 0).
law(all(joined, L), L, [[0,j(apart,a,b)]]).
p(differ, X) :- one(differ), dif(A, B),
    catch(( A = f(C), p(differ, Y), Y == 0, throw(e(C)) ), e(_), ( ( A = 1, B = 1 ) -> X = equal ; X = differ )).
p(differ, 0).
law(all(differ, L), L, [[0,differ]]).
p(when, X) :- one(when), when((nonvar(A), nonvar(B)), R = ran),
    catch(( A = 1, p(when, Y), Y == 0, throw(e) ), e, ( B = 2, seen(R, P), A = 3, seen(R, Q), X = w(P, Q) )).
p(when, 0).
law(all(when, L), L, [[0,w(free,ran)]]).

% Of two variables that wait, the younger refers to the older, also in the new branch.
p(ages, X) :- one(ages), put_attr(B, mark, b), put_attr(C, mark, c),
    catch(( p(ages, D), ( B @< C -> O = kept ; O = turned ) ), _, true), seen(s(C, B), _), D == 0, X = O.
p(ages, 0).
law(all(ages, L), L, [[0,kept]]).
p(residue, V) :- one(residue), dif(A, 1),
    call_residue_vars(( dif(B, 2), p(residue, Y), Y == 0 ), Vars), length(Vars, V), A = B.
p(residue, 0).
law(all(residue, L), L, [[0,1]]).

/* ----- Values since the entry ----- */

% The answer itself has given its value inside of the catcher.
p(answer, X) :- one(answer), catch(( p(answer, Y), Y == 0, throw(e) ), e, seen(Y, X)).
p(answer, 0).
law(all(answer, L), L, [[0,free]]).
% A collection makes no difference, nor does it that the goal never succeeds.
p(collected, X) :- one(collected), A = f(U),
    catch(( Z = 1, U = 2, garbage_collect, p(collected, Y), Y == 0, throw(ball) ), ball,
          ( seen(Z, V), seen(U, W), X = r(V, W, A) )).
p(collected, 0).
law(all(collected, L), L, [[0,r(free,free,f(_))]]).
:- dynamic did/1.
p(failing, X) :- one(failing), garbage_collect, p(failing, Y), assertz(did(Y)), X = Y, fail.
p(failing, 0).
p(failing, 1).
law(( retractall(did(_)), all(failing, L), findall(Y, did(Y), Ys0), msort(Ys0, Ys) ), L-Ys, [[0,1]-[0,1]]).
p(inside, X) :- one(inside), put_attr(Z, mark, v(U)),
    catch(( U = 1, p(inside, Y), Y == 0, throw(e) ), e, ( val(Z, mark, v(V)), seen(V, X) )).
p(inside, 0).
law(all(inside, L), L, [[0,free]]).
p(shared, V) :- one(shared), A = s(B, C, B), catch(( B = C, p(shared, Y), Y == 0, throw(e) ), e, true),
    ( B == C -> V = same ; A = s(1, _, V) ).
p(shared, 0).
law(all(shared, L), L, [[0,1]]).
p(cyclic, V) :- one(cyclic), A = s(A, B), catch(( B = 1, p(cyclic, Y), Y == 0, throw(e) ), e, true),
    ( var(B) -> A = s(_, V0), V0 = 7, A = s(s(s(_, V1), _), _), V = V1 ; V = bound ).
p(cyclic, 0).
law(all(cyclic, L), L, [[0,7]]).

% The end of a scope for one answer does not concern the others, whatever is known at the read.
:- table first/1, last/1, amid/1, limited/1.
tried(Y, X) :- ( Y = 1 -> throw(c(Y)) ; X = r(Y) ).
first(1). first(2).
first(X) :- catch(( first(Y), integer(Y), tried(Y, X) ), c(K), X = f(K)).
last(X) :- catch(( last(Y), integer(Y), tried(Y, X) ), c(K), X = f(K)).
last(1). last(2).
amid(1).
amid(X) :- catch(( amid(Y), integer(Y), tried(Y, X) ), c(K), ( X = f(K) ; X = g(K) )).
amid(2).
deep(0) :- !.
deep(N) :- M is N-1, deep(M), true.
limited(1). limited(2).
limited(X) :-
    call_with_inference_limit(( limited(Y), integer(Y), ( Y = 1 -> deep(100) ; X = r(Y) ) ), 45, D),
    ( D == inference_limit_exceeded -> X = deep ; true ).
found(X, G, L) :- abolish_all_tables, findall(X, G, L0), msort(L0, L).
law(found(X, first(X), L), L, [[1,2,f(1),r(2)]]).
law(found(X, last(X), L), L, [[1,2,f(1),r(2)]]).
law(found(X, amid(X), L), L, [[1,2,f(1),g(1),r(2)]]).
law(found(X, limited(X), L), L, [[1,2,deep,r(2)]]).

/* ----- Conditions ----- */

% call_delays/2 behind a read tells what it has met itself, also in a branch that began elsewhere.
:- table u/0, v/0, d/1.
u :- tnot(u).
v :- tnot(v).
d(1) :- u, call_delays(v, _), call_delays(d(Y), _), Y == 0.
d(0).
law(( findall(X-D, call_delays(d(X), D), L0), msort(L0, L) ), L, [[0-true, 1-d(1)]]).

/* ----- Monotonic tables ----- */

% The goals before the read of a relation that has grown do not run again, whatever they let wait.
:- dynamic (row/1, row2/1) as monotonic.
:- table (m/1, k/1, k2/1) as monotonic.
m(X) :- one(m), dif(X, 2), row(Y), X is Y+1.
k(X) :- assertz(did(k)), dif(X, 2), k2(Y), X is Y+1.
k2(X) :- row2(X).
grown(G, X, Name, [A, B, C]) :-
    abolish_all_tables, findall(L, ( member(N, [0, 1, 2]), Fact =.. [Name, N], assertz(Fact), findall(X, G, L0), msort(L0, L) ), [A, B, C]).
law(( retractall(token(_)), assertz(token(m)), grown(m(X), X, row, L) ), L, [[[1], [1], [1, 3]]]).
law(( retractall(did(_)), grown(k(X), X, row2, L), findall(D, did(D), Ds) ), L-Ds, [[[1], [1], [1, 3]]-[k]]).

:- if(\+ current_predicate(assigns/1)).
:- initialization(( check_laws(table_captures), halt )).
:- endif.
