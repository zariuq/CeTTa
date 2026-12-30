:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(time)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(thread)).
:- use_module(library(yall)).
:- discontiguous law/3.

/* What is known about integers meets everything else that a program does. */

dom(X, D) :- ( integer(X) -> D = X ; fd_dom(X, D) ).
work :- numlist(1, 100000, L), msort(L, M), M == L.
:- table t/1, u/2.
t(X) :- X in 1..3.
u(X, Y) :- X in 0..5, Y #= X+1.
:- dynamic f/1.

/* Going back, and collections of memory in between. */
law(( X in 1..9, ( X #> 5, fail ; dom(X, D) ) ), D, [1..9]).
law(( [X,Y] ins 1..9, X #< Y, member(X, [3,8,9]), dom(Y, D), dom(X, E) ), D-E, [4..9-3,9-8]).
law(( X #= 2*Y, Y in 1\/3, garbage_collect, X #> 2, garbage_collect ), X-Y, [6-3]).
law(( X+Y+Z #= 10, [X,Y,Z] ins 0..9, X = 1, garbage_collect, Y = 2 ), Z, [7]).
law(( [X,Y] ins 1..3, X #< Y, member(X, [1,2,3]), garbage_collect, dom(Y, D) ), X-D, [1-2..3,2-3]).
law(( X in 1..9, member(A, [1,2,3]), garbage_collect, X #> A*2, garbage_collect, dom(X, D) ), A-D, [1-3..9,2-5..9,3-7..9]).
law(( X #= Y+Z, X = 5, garbage_collect, member(Y, [2,3]), garbage_collect ), Y-Z, [2-3,3-2]).
law(( X+Y+Z #= 10, Z = 4, garbage_collect, X = Y, garbage_collect ), X, [3]).
law(( length(L, 3), L ins 1..3, all_different(L), garbage_collect, L = [_,2,_], garbage_collect, label(L) ), L, [[1,2,3],[3,2,1]]).
law(( X in 0..3, Y #= X*X, member(Z, [1,2]), garbage_collect, X #>= Z, garbage_collect, label([X]) ), X-Y, [1-1,2-4,3-9,2-4,3-9]).
law(( B #<==> (X #> 3), X in 2..5, garbage_collect, label([B, X]) ), B-X, [0-2,0-3,1-4,1-5]).
law(( X in 1..9, Y #= X+1, work, X #> 5, work, dom(Y, D) ), D, [7..10]).
law(( [X,Y] ins 1..4, X + Y #= 5, member(X, [1,2,3]), work, dom(Y, D) ), X-D, [1-4,2-3,3-2]).

/* Copies take along what they do not show. */
law(( X in 1..3, copy_term(X, Y), X = 2, dom(Y, D), dom(X, E) ), D-E, [1..3-2]).
law(( X #= 2*Y, Y in 1\/3, copy_term(X, C), member(C, [1,2,3,4,5,6,7]) ), C, [2,6]).
law(( [X,Y] ins 1..3, X #< Y, copy_term(X-Y, A-B), A #> 1, X = 1 ), A-B, [2-3]).
law(( X #= 2*Y, Y in 1\/3, findall(X, member(_, [a,b]), [P,Q]), findall(P, label([P]), L), Q = Q ), L, [[2,6]]).
law(( [X,Y] ins 1..3, X #< Y, bagof(V, member(V, [X,Y]), Vs), maplist(dom, Vs, L) ), L, [[1..2,2..3]]).
law(( X in 1..2, bagof(X-V, member(V, [a,b]), Vs), length(Vs, L) ), V-L, [_369024-2]).
law(( X in 3..4, setof(X, label([X]), L) ), L, [[3,4]]).

/* Tests, exceptions and global variables. */
law(( X in 1..5, \+ ( X #> 3, X #< 3 ), \+ X = 9, dom(X, D) ), D, [1..5]).
law(( catch(( X in 1..3, X #> 1, throw(e(X)) ), e(Y), dom(Y, D)) ), D, [2..3]).
law(( X in 1..3, catch(( X #> 1, throw(oops) ), oops, true), dom(X, D) ), D, [1..3]).
law(( X in 1..3, b_setval(v24, X), X #> 1, b_getval(v24, Y), dom(Y, D) ), D, [2..3]).
law(( ( X in 1..3, nb_setval(v25, X), fail ; true ), nb_getval(v25, Y), dom(Y, D) ), D, [1..3]).
law(( ( X #= 2*Y, Y in 1\/3, nb_setval(v26, X), fail ; true ), nb_getval(v26, Z), member(Z, [1,2,3,4,5,6]) ), Z, [2,6]).
law(( ( X #= Y+1, Y in 1..3, nb_setval(v27, X-Y), garbage_collect, fail ; true ), garbage_collect, nb_getval(v27, Z-W), Z #> 3 ), Z-W, [4-3]).
law(( member(A, [1,2]), ( A =:= 1 -> X in 1..9, X #\= 5, nb_setval(v28, X), fail ; nb_getval(v28, Y), dom(Y, D) ) ), D, [1..4\/6..9]).
law(( X in 1..3, assertz(f(X)), f(Y), ( attvar(Y) -> V = att ; V = plain ), retractall(f(_)) ), V, [plain]).

/* What a program sees of the variables. */
law(( call_residue_vars(( X #> Y, Z in 1..3, Z = 2 ), Vs), length(Vs, N), X-Y = _-_ ), N, [2]).
law(( X in 1..3, call_residue_vars(( Y in 1..2, garbage_collect, Y #>= 1 ), Vs), length(Vs, N), X = 1 ), N, [1]).
law(( call_residue_vars(( _ in 1..5, garbage_collect ), Vs), length(Vs, N) ), N, [1]).
law(( X #= 2*Y, Y #< Z, term_attvars(f(X), Vs), length(Vs, N), Z = Z ), N, [3]).
law(( X in 1..3, ( attvar(X) -> A = yes ; A = no ) ), A, [yes]).
law(( X in 1..3, del_attr(X, clpfd), ( attvar(X) -> A = yes ; A = no ) ), A, [no]).
law(( X in 1..3, term_attvars(X, Vs), maplist(del_attrs, Vs), ( attvar(X) -> A = yes ; A = no ) ), A, [no]).
law(( X in 1..3, copy_term_nat(X, Y), ( attvar(Y) -> A = yes ; A = no ) ), A, [no]).

/* Beside other goals that wait. */
law(( X in 1..3, dif(X, 2), findall(X, label([X]), L) ), L, [[1,3]]).
law(( [X,Y] ins 1..2, when(ground(X+Y), S is X+Y), X #< Y ), S, [3]).
law(( X in 1..3, freeze(X, X =\= 2), findall(X, label([X]), L) ), L, [[1,3]]).

/* Tables, limits, engines and threads. */
law(( t(X), dom(X, D) ), D, [1..3]).
law(( u(X, Y), X #> 3, dom(Y, D) ), D, [5..6]).
law(( catch(call_with_time_limit(0.5, ( X #> Y, Y #> X, [X,Y] ins 0..1000000000 )), E, true) ), E, [time_limit_exceeded]).
law(( call_with_inference_limit(( X in 1..3, label([X]) ), 100000, _), N = X ), N, [1,2,3]).
law(( X in 4..6, engine_create(X, label([X]), E), engine_next(E, A), engine_next(E, B), engine_destroy(E) ), A-B, [4-5]).
law(( X in 1..3, message_queue_create(Q), thread_send_message(Q, m(X)), thread_get_message(Q, m(Y)), ( attvar(Y) -> V = att ; V = plain ), message_queue_destroy(Q) ), V, [att]).
law(( X in 1..9, X #> 3, thread_self(Me), thread_create(( Y in 0..5, Y #> 3, fd_dom(Y, D), thread_send_message(Me, seen(D)) ), Id), thread_join(Id, S), thread_get_message(seen(E)), dom(X, F) ), S-E-F,
    [true-(4..5)-(4..9)]).
law(( X in 1..3, Y #= X+1, concurrent_maplist([Z, V]>>( Z in 0..9, Z #> 7, label([Z]), V = Z ), [_, _], Vs), dom(Y, D) ), Vs-D, [[8, 8]-(2..4)]).

/* Unification and comparison. */
law(( [X,Y] ins 1..5, X #< 4, Y #> 2, f(X,Y,X) = f(Y,_,Z), dom(Z, D) ), D, [3]).
law(( X in 1..3, Y in 5..9, X = Y ), x, []).
law(( X #\= Y, X in 1..2, Y in 1..2, ( X = Y -> D = same ; D = other ) ), D, [other]).
law(( X in 1..3, ( subsumes_term(X, 5) -> D = yes ; D = no ) ), D, [no]).
law(( X in 1..3, Y in 1..3, ( X =@= Y -> D = yes ; D = no ) ), D, [yes]).

/* A variable that nobody can name any more has its value in what waits. */
one_left(Y, Z) :- [X, Y, Z] ins 0..5, X+Y #= Z+1, X #< 1.
one_true(Y, B) :- X in 2..4, B #<==> ( X+Y #> 7 ), Y in 0..9, X #> 3.
collect(0) :- !.
collect(N) :- garbage_collect, M is N-1, collect(M).
law(( member(N, [0, 1, 2, 3]), one_left(Y, _), collect(N), term_attvars(Y, Vs), length(Vs, V), call_residue_vars(( one_left(U, _), collect(N) ), Rs), length(Rs, R), U = Y ), V-R,
    [2-2, 2-2, 2-2, 2-2]).
law(( member(N, [0, 1, 3]), one_left(Y, Z), collect(N), Z #> 2, collect(N), label([Y, Z]) ), Y-Z, [4-3, 5-4, 4-3, 5-4, 4-3, 5-4]).
law(( member(N, [0, 1, 3]), one_true(Y, B), collect(N), copy_term(Y-B, U-C), U #< 4, collect(N), dom(B, D) ), C-D, [0-(0..1), 0-(0..1), 0-(0..1)]).
law(( X in -2..3, Y in -3..0, Z in 0\/2..5, scalar_product([-2, 2], [Y, Z], #=, X), collect(2), dom(X, D), Y #< 0 ), X-Y-Z-D, [2-(-1)-0-(0..2)]).

/* What waited first runs first. It sees the values of a unification, but not what
   follows from them, whether memory is collected meanwhile or not. */
law(( member(N, [0, 1, 2]), freeze(X, ( collect(N), dom(Y, D) )), X in 1..5, X #< Y, Y in 0..9, member(X, [7, 3]), collect(N), dom(Y, E) ), D-E, [(2..9)-(4..9), (2..9)-(4..9), (2..9)-(4..9)]).
law(( member(N, [0, 1, 2]), freeze(X, ( collect(N), dom(Z, D) )), freeze(Y, collect(N)), [X, Y] ins 1..5, X+Y #= Z, [X, Y] = [2, 3], dom(Z, E) ), D-E, [(2..10)-5, (2..10)-5, (2..10)-5]).
law(( member(N, [0, 1, 2]), freeze(X, ( collect(N), copy_term(Y, C, G), length(G, K), maplist(call, G), dom(C, D) )), X in 1..5, X #< Y, Y in 0..9, X = 3 ), K-D, [2-(4..9), 2-(4..9), 2-(4..9)]).
law(( member(N, [0, 1, 2]), freeze(X, collect(N)), B #<==> ( X #> 2 ), X in 1..5, X = 3 ), B, [1, 1, 1]).
law(( member(N, [0, 1, 2]), freeze(X, collect(N)), [X, Y] ins 1..5, X #\= Y, [X, Y] = [3, 3] ), X, []).
law(( member(N, [0, 1, 2]), freeze(X, collect(N)), freeze(Y, collect(N)), [X, Y] ins 1..5, X #\= Y, [X, Y] = [3, 4] ), X-Y, [3-4, 3-4, 3-4]).
law(( member(N, [0, 1, 2]), freeze(X, collect(N)), X in 1..5, X #< Y, catch(X = a, error(E, _), true), dom(Y, D) ), E-D, [type_error(integer, a)-(2..sup), type_error(integer, a)-(2..sup), type_error(integer, a)-(2..sup)]).
law(( member(N, [0, 1, 2]), freeze(X, ( member(Z, [1, 2]), collect(N) )), X in 1..5, X #< Y, X = 3, Z = 2, dom(Y, D) ), D, [4..sup, 4..sup, 4..sup]).
law(( member(N, [0, 1, 2]), freeze(X, ( dom(Z, D), collect(N) )), [X, Y, Z] ins 1..3, all_distinct([X, Y, Z]), [X, Y] = [1, 3] ), D-Z, [(1..3)-2, (1..3)-2, (1..3)-2]).
law(( member(N, [0, 1, 2]), freeze(X, ( collect(N), dom(Y, D) )), tuples_in([[X, Y]], [[1, 2], [3, 4], [3, 5]]), X = 3, dom(Y, E) ), D-E, [(2\/4..5)-(4..5), (2\/4..5)-(4..5), (2\/4..5)-(4..5)]).
odd(X) :- Z in 0..100, W in 0..100, X+2*Z #= 2*W+1.
law(( member(N, [0, 1, 2, 3]), freeze(X, collect(N)), X in 1..5, odd(X), member(X, [4, 3, 2, 5]) ), X, [3, 5, 3, 5, 3, 5, 3, 5]).
law(( member(N, [0, 1, 2, 3]), freeze(X, collect(N)), freeze(Y, collect(N)), [X, Y] ins 1..5, odd(X), odd(Y), X #\= Y, member([X, Y], [[3, 3], [4, 3], [3, 4], [5, 3]]) ), X-Y, [5-3, 5-3, 5-3, 5-3]).
law(( member(N, [0, 1, 2]), freeze(X, ( catch(( collect(N), throw(stop) ), stop, true), collect(N) )), X in 1..5, odd(X), X = 5 ), X, [5, 5, 5]).
law(( member(N, [0, 1, 2]), freeze(X, ( collect(N), Y #< 4 )), X in 1..5, X #< Y, Y in 0..9, member(X, [4, 3, 2]) ), X-Y, [2-3, 2-3, 2-3]).

/* Memory is collected while a constraint computes. */
:- multifile clpfd:run_propagator/2.
clpfd:run_propagator(next(X, Y, N), State) :-
    user:collect(N), ( integer(X) -> clpfd:kill(State), Z is X+1, Y = Z ; clpfd:fd_inf(X, L), integer(L) -> M is L+1, user:collect(N), Y #>= M ; true ).
next(X, Y, N) :- clpfd:make_propagator(next(X, Y, N), P), clpfd:init_propagator(X, P), clpfd:init_propagator(Y, P), clpfd:trigger_once(P).
law(( member(N, [0, 1, 2]), X in 0..9, Y in 0..9, Z #= X+Y, next(X, Y, N), X #> 3, dom(Y, D), dom(Z, E), member(X, [5, 9, 7]) ), X-Y-Z-D-E,
    [5-6-11-(5..9)-(9..18), 7-8-15-(5..9)-(9..18), 5-6-11-(5..9)-(9..18), 7-8-15-(5..9)-(9..18), 5-6-11-(5..9)-(9..18), 7-8-15-(5..9)-(9..18)]).
law(( numlist(1, 5000, L), element(I, L, V), V #> 4998, fd_size(I, S), findall(I, label([I]), Is) ), S-Is, [2-[4999, 5000]]).

/* One propagation with long numbers. */
fac(0, 1).
fac(N, F) :- N #> 0, M #= N-1, F #= N*G, fac(M, G).
law(( fac(40, F), fac(N, F) ), N, [40]).

/* A relation has its truth value as soon as its expressions are the same in any case. */
law(( member(R, [X #= max(-3, X), X #\= max(-3, X), X^1 #= X, X*Y #= X, X // 1 #>= X, X // Z #= X]),
      X in 0..5, Y = 1, Z in 0..1, B #<==> R, dom(B, D) ), D, [1, 0, 1, 1, 1, 0..1]).

/* A label can be cut, and a goal that waits for a variable sees what is known by then. */
domain(M, X, Y, Z) :- X in 1..2, Y in 1..2, Z in 1..2, Y #=< Z, Y #\= Z, freeze(Y, write(wake)), ( M = strong -> Y #= 1 ; true ).
show(M, answer(X, Y, Z, Seen)) :- domain(M, X, Y, Z), label([X]), ( var(Y) -> Seen = open ; Seen = known ), label([Y, Z]).
commit_seen(M, X) :- domain(M, X, Y, Z), label([X]), ( var(Y) -> ! ; true ), label([Y, Z]).
law(( member(G-T, [show(weak, A)-A, show(strong, A)-A, commit_seen(weak, B)-B, commit_seen(strong, B)-B]), with_output_to(string(S), findall(T, G, L)) ), L-S,
    [[answer(1, 1, 2, open), answer(2, 1, 2, open)]-"wakewake", [answer(1, 1, 2, known), answer(2, 1, 2, known)]-"wake", [1]-"wake", [1, 2]-"wake"]).
/* All variables that a propagation leaves with one value have it before a goal runs that waits for one of them. */
k(V) :- ( var(V) -> write(open) ; write(V) ).
law(( member(G, [( [X, Y] ins 1..3, freeze(X, ( write(x), k(Y) )), freeze(Y, ( write(y), k(X) )), X+Y #= 6 ),
      ( X in 1..3, Y in 1..3, X+Y #= Z, freeze(X, k(Z)), freeze(Y, k(Z)), [X, Y] = [2, 3] ),
      ( X in 1..3, X #< Y, freeze(X, k(Z)), Z #= X+1, X = 2, k(Y) ),
      ( freeze(X, write(before)), X in 1..3, X = 5 ), ( X in 1..3, freeze(X, write(after)), X = 5 )]),
      with_output_to(string(S), ( G -> true ; write(no) )) ), S, ["x3y3", "55", "3open", "beforeno", "no"]).


/* Formulas, tables and different numbers meet all of this as well. A formula that is decided states relations, here with a variable of their own. */
both(B, X, Y) :- B #<==> ( X*Y+1 #> 7 #/\ X #< Y ), [X, Y] ins 0..4.
rows(X, Y, Z) :- tuples_in([[X, Y, Z]], [[1, 2, 3], [1, 3, 3], [2, 2, 4], [2, 5, 100000000000000000000], [3, 3, 4]]).
:- table s/2, v/3.
s(B, X) :- X in 0..9, B #<==> X #> 3.
v(X, Y, Z) :- rows(X, Y, Z).
law(( member(N, [0, 1, 2]), both(B, X, Y), collect(N), copy_term(B-X-Y, C-U-V), C = 1, collect(N), dom(U, D), findall(U-V, label([U, V]), L), dom(B, E) ), D-L-E,
    [(2..3)-[2-4, 3-4]-(0..1), (2..3)-[2-4, 3-4]-(0..1), (2..3)-[2-4, 3-4]-(0..1)]).
law(( member(N, [0, 2]), both(B, X, Y), findall(S, ( member(B, [1, 0]), collect(N), findall(X-Y, label([X, Y]), L), length(L, S) ), Sizes), dom(X, D) ), Sizes-D, [[2, 23]-(0..4), [2, 23]-(0..4)]).
law(( both(B, X, Y), ( B = 1, collect(1), fail ; true ), \+ ( B = 1, X = 1 ), catch(( B = 1, throw(e(X)) ), e(X1), true), dom(X1, D), dom(X, E), Y = 4, X = 2 ), D-E-B, [(2..3)-(0..4)-1]).
law(( ( both(B, X, Y), nb_setval(v40, B-X-Y), fail ; true ), collect(2), nb_getval(v40, 1-U-V), collect(1), label([U, V]) ), U-V, [2-4, 3-4]).
law(( s(B, X), X in 2..5, member(B, [1, 0]), dom(X, D) ), D, [4..5, 2..3]).
law(( both(B, X, Y), message_queue_create(Q), thread_send_message(Q, m(B, X, Y)), thread_get_message(Q, m(1, U, V)), message_queue_destroy(Q), dom(B, D), findall(U-V, label([U, V]), L) ), D-L, [(0..1)-[2-4, 3-4]]).
law(( both(B, X, Y), bagof(X-V, member(V, [B, Y]), [X1-B1, _-Y1]), B1 = 1, dom(X1, D), Y1 = 4 ), D, [2..3]).
law(( member(N, [0, 1, 2]), rows(X, Y, Z), collect(N), copy_term(X-Y-Z, U-V-W), X #> 1, collect(N), Y #< 5, dom(Z, D), W #> 4, dom(X, E) ), U-V-W-D-E,
    [2-5-100000000000000000000-4-(2..3), 2-5-100000000000000000000-4-(2..3), 2-5-100000000000000000000-4-(2..3)]).
law(( rows(X, Y, Z), ( X = Y, dom(X, D), dom(Z, E) ; Y = Z, D = X, E = Y ; X = Z, D = no, E = no ) ), D-E, [(2..3)-4, 1-3]).
law(( ( rows(X, Y, Z), nb_setval(v41, X-Y-Z), fail ; true ), collect(1), nb_getval(v41, 2-V-W), dom(V, D), V #\= 2 ), D-W, [(2\/5)-100000000000000000000]).
law(( v(X, Y, Z), X #\= 1, dom(Y, D), dom(Z, E) ), D-E, [(2..3\/5)-(4\/100000000000000000000)]).
law(( member(N, [0, 1]), length(L, 4), L ins 1..4, all_distinct(L), collect(N), copy_term(L, [A,B|_]), ( [A, B] = [1, 2], dom(A, D) ; A = B, D = no ), L = [_, 3|_], collect(N), maplist(dom, L, Ds) ), D-Ds,
    [1-[1..2\/4, 3, 1..2\/4, 1..2\/4], 1-[1..2\/4, 3, 1..2\/4, 1..2\/4]]).
law(( both(B, X, Y), copy_term(B-X-Y, 1-U-V, Goals), maplist(call, Goals), findall(U-V, label([U, V]), L) ), L, [[2-4, 3-4]]).

:- initialization(( check_laws(known_integers), halt )).
