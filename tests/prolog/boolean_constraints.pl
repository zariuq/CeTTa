:- use_module(laws).
:- use_module(library(clp/clpb)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Boolean constraints, checked against truth tables and the examples of the manual. */

error_of(G, R) :- catch(( G -> R = yes ; R = no ), error(E, _), R = E).
answer(G, X, R) :- ( G -> R = X ; R = no ).
plain(X, Y) :- copy_term(X, Y, _).
/* The answer with its constraints, as the toplevel shows them. A system can have a variable of its own for an
 * atom, and shows no constraint for it. */
shown(Xs, Ys-Es) :- copy_term(Xs, Ys, Gs), term_variables(Ys, Vs), of_the_answer(Gs, Vs, Es).
of_the_answer([], _, []).
of_the_answer([clpb:G|Gs], Vs, Es) :-
    ( G = sat(X=:=A), atom(A), \+ ( member(V, Vs), V == X ) -> Es = Es1 ; Es = [G|Es1] ), of_the_answer(Gs, Vs, Es1).

/* The examples of the manual. */
law(( sat(X*Y), shown([X, Y], R) ), R, [[1, 1]-[]]).
law(sat(X * ~X), X, []).
law(( taut(X * ~X, T), shown([X], R) ), T-R, [0-([X1]-[sat(X1=:=X1)])]).
law(( sat(X^Y^(X+Y)), shown([X, Y], R) ), R, [[A, B]-[sat(A=:=A), sat(B=:=B)]]).
law(( sat(X*Y + X*Z), labeling([X, Y, Z]) ), [X, Y, Z], [[1, 0, 1], [1, 1, 0], [1, 1, 1]]).
law(( sat(X =< Y), sat(Y =< Z), taut(X =< Z, T), shown([X, Y, Z], R) ), T-R, [1-([A, B, C]-[sat(A=:=A*B), sat(B=:=B*C)])]).
law(( sat(1#X#a#b), shown([X], R) ), R, [[A]-[sat(A=:=a#b)]]).
law(( sat(A =< B), Vs = [A, B], sat_count(+[1|Vs], Count), shown(Vs, R) ), Count-R, [3-([X, Y]-[sat(X=:=X*Y)])]).
law(( length(Vs, 120), sat_count(+Vs, Or), sat_count(*(Vs), And) ), Or-And, [1329227995784915872903807060280344575-1]).
law(( sat(X=:=1), X = 1+0 ), X, []).
law(( X = 1+0, sat(X=:=1), X = 1+0 ), X, [1+0]).
nand_gate(X, Y, Z) :- sat(Z =:= ~(X*Y)).
exclusive_or(X, Y, Z) :- nand_gate(X, Y, T1), nand_gate(X, T1, T2), nand_gate(Y, T1, T3), nand_gate(T2, T3, Z).
law(( exclusive_or(x, y, Z), taut(Z =:= x#y, T) ), T, [1]).
law(( exclusive_or(X, Y, Z), taut(Z =:= X#Y, T) ), T, [1]).
pigeons(I, J, Rows, Cs) :- length(Rows, I), rows(Rows, J), columns(J, Rows, Columns), cards(Rows, [1], Cs1), cards(Columns, [0, 1], Cs2), append(Cs1, Cs2, Cs).
rows([], _).
rows([R|Rs], J) :- length(R, J), rows(Rs, J).
columns(J, Rows, Columns) :- ( J =:= 0 -> Columns = [] ; column(Rows, C, Rest), Columns = [C|Cs], J1 is J-1, columns(J1, Rest, Cs) ).
column([], [], []).
column([[X|R]|Rows], [X|C], [R|Rest]) :- column(Rows, C, Rest).
cards([], _, []).
cards([Xs|Xss], Is, [card(Is, Xs)|Cs]) :- cards(Xss, Is, Cs).
law(( pigeons(6, 5, _, Cs), sat(*(Cs)) ), yes, []).
law(( pigeons(2, 3, Rows, Cs), sat(*(Cs)), append(Rows, Vs), labeling(Vs) ), Rows,
    [[[0,0,1],[0,1,0]], [[0,0,1],[1,0,0]], [[0,1,0],[0,0,1]], [[0,1,0],[1,0,0]], [[1,0,0],[0,0,1]], [[1,0,0],[0,1,0]]]).

/* Each operation. */
law(( member(E, [X+Y, X*Y, X#Y, X=:=Y, X=\=Y, X=<Y, X>=Y, X<Y, X>Y, ~X, X^(X*Y), +([X, Y]), *([X, Y]), +([]), *([]), card([1], [X, Y]), card([0-1], [X, Y]), card([0, 2], [X, Y]), card([], [X])]),
      findall(X-Y, ( sat(E), labeling([X, Y]) ), L0), sort(L0, L) ), L,
    [[0-1, 1-0, 1-1], [1-1], [0-1, 1-0], [0-0, 1-1], [0-1, 1-0], [0-0, 0-1, 1-1], [0-0, 1-0, 1-1], [0-1], [1-0], [0-0, 0-1], [0-1, 1-1], [0-1, 1-0, 1-1], [1-1], [], [0-0, 0-1, 1-0, 1-1],
     [0-1, 1-0], [0-0, 0-1, 1-0], [0-0, 1-1], []]).
law(( member(Is, [[0], [1], [2-3], [0, 3], [1-1, 3], [4], [3-1], [-1-0]]), findall([X, Y, Z], ( sat(card(Is, [X, Y, Z])), labeling([X, Y, Z]) ), L), length(L, N) ), N, [1, 3, 4, 2, 4, 0, 0, 1]).
law(( sat(card([2], [X, X, Y])), labeling([X, Y]) ), [X, Y], [[1, 0]]).

/* Values and equations that follow. */
law(( sat(X+Y), sat(X+ ~Y) ), X, [1]).
law(( sat(X =< Y), sat(Y =< X), plain([X, Y], R) ), R, [[A, A]]).
law(( sat(card([0, 3], [X, Y, Z])), plain([X, Y, Z], R) ), R, [[A, A, A]]).
law(( sat(X=:=Y*Z), member(G, [X=1, X=Y, Y=0, Z=1, ( X=0, Y=1 )]), G, shown([X, Y, Z], R) ), R,
    [[1, 1, 1]-[], [A, A, B]-[sat(A=:=A*B)], [0, 0, C]-[sat(C=:=C)], [D, D, 1]-[sat(D=:=D)], [0, 1, 0]-[]]).
law(( sat(X#Y), sat(Y#Z), plain([X, Y, Z], R) ), R, [[A, _, A]]).
law(( sat(X#Y), X = Y ), X, []).
law(( sat(X+Y), X = Y ), X-Y, [1-1]).
law(( sat(X+Y), X = ~Z, Z = 1 ), Y, [1]).
law(( sat(X=:=Y*Z), [X, Y, Z] = [1, 1, B] ), B, [1]).
law(( sat(X=:=Y*Z), [X, Y, Z] = [1, 1, 0] ), X, []).
law(( sat(X+Y), ( X = 0, Y = 0 ; Y = 0 ) ), X, [1]).

/* An atom has both values. */
law(( member(E, [a, ~a, a + ~a, a*b, X=:=a, X*a, X+a, X#a, a=<X, a*b=<a]), answer(sat(E), yes, R) ), R, [no, no, yes, no, yes, no, yes, yes, yes, yes]).
law(( sat(X=:=a), sat(Y=:= ~a), sat(Z=:= ~a), shown([X, Y, Z], R) ), R, [[a, A, A]-[sat(A=\=a)]]).
law(( sat(X=:=a#Y), labeling([Y]), shown([X, Y], R) ), R, [[a, 0]-[], [A, 1]-[sat(A=\=a)]]).
law(( sat(X=:=a#Y), labeling([X, Y]) ), X-Y, []).
law(( sat(X=:=a), member(G, [X=a, X=b, X=1, X=0]), answer(G, X, R) ), R, [a, no, no, no]).

/* Truth in all cases, in none, or neither. */
law(( member(E, [1, 0, a, a+ ~a, a=<b, X, X+ ~X, X* ~X, X#a]), ( taut(E, T) -> true ; T = no ) ), T, [1, 0, 0, 1, 0, no, 1, 0, no]).
law(( sat(X =< Y), member(E, [X* ~Y, ~X+Y, X, X=:=Y, X=:=X*Y]), ( taut(E, T) -> true ; T = no ) ), T, [0, 1, no, no, 1]).

/* The values are 0 and then 1. The order of the variables is that of their first occurrence in a constraint. */
law(labeling([X, Y]), X-Y, [0-0, 0-1, 1-0, 1-1]).
law(labeling([Y, X]), X-Y, [0-0, 1-0, 0-1, 1-1]).
law(( sat(X+Y), labeling([Y, X]) ), X-Y, [0-1, 1-0, 1-1]).
law(( sat(Y+X), labeling([X, Y]) ), X-Y, [1-0, 0-1, 1-1]).
law(( sat(X>=Y), labeling([X, Y]) ), X-Y, [0-0, 1-0, 1-1]).
law(( sat(X=<Y), sat(Y=<Z), labeling([Z, X]), plain([X, Y, Z], R) ), R, [[0, 0, 0], [0, _, 1], [1, 1, 1]]).
law(( sat(X#Y), labeling([X, 1, X]) ), X-Y, [0-1, 1-0]).

/* Numbers of solutions. */
law(( member(E, [X+Y, +([1, X, Y]), X, X*X, 1, 0, X^(X#Y), +([])]), sat_count(E, N) ), N, [3, 4, 1, 1, 1, 0, 4, 0]).
law(( sat(X=<Y), member(E, [X, Y, X+1, X+Y, +([1, X, Y])]), sat_count(E, N) ), N, [1, 1, 2, 2, 3]).
law(( sat(X#Y), sat_count(+([1, X, Y]), N), sat_count(X*Y, M) ), N-M, [2-0]).

/* Optima, all of them. */
law(( member(Ws, [[1, 1], [1, 2], [-1, -2], [0, 0]]), findall([X, Y, M], ( sat(X#Y), weighted_maximum(Ws, [X, Y], M) ), L) ), L,
    [[[0, 1, 1], [1, 0, 1]], [[0, 1, 2]], [[1, 0, -1]], [[0, 1, 0], [1, 0, 0]]]).
law(( sat(X=<Y), weighted_maximum([3], [X], M) ), [X, Y, M], [[1, 1, 3]]).
law(( sat(card([2], [X, Y, Z])), weighted_maximum([1, 1, 1], [Z, X, Y], M) ), [X, Y, Z, M], [[0, 1, 1, 2], [1, 0, 1, 2], [1, 1, 0, 2]]).
law(( sat(X#Y), weighted_maximum([1, 1], [X, Y], 2) ), X, []).
law(weighted_maximum([1], [_, _], M), M, []).

/* A random solution is a solution, and the same one for the same seed. */
law(( between(1, 30, Seed), findall([X, Y, Z], ( sat(card([1], [X, Y, Z])), random_labeling(Seed, [X, Y, Z]) ), L), \+ ( L = [S], msort(S, [0, 0, 1]) ) ), Seed, []).
law(( findall(X-Y, ( member(_, [1, 2]), sat(X+Y), random_labeling(7, [X, Y]) ), [S1, S2]), answer(S1 == S2, same, R) ), R, [same]).

/* Random formulas over three variables, against their truth tables. */
next(S0, S) :- S is (S0*1103515245+12345) mod 2147483648.
pick(S0, N, K, S) :- next(S0, S), K is (S // 65536) mod N.
formula(Depth, Vs, S0, E, S) :-
    pick(S0, 9, K, S1),
    (   ( Depth =:= 0 ; K =:= 0 ) -> pick(S1, 3, I, S), nth0(I, Vs, E)
    ;   Depth1 is Depth-1, formula(Depth1, Vs, S1, A, S2), formula(Depth1, Vs, S2, B, S), nth1(K, [A+B, A*B, A#B, A=:=B, A=<B, ~A, card([1], [A, B, A]), A>B], E)
    ).
true(X, B) :- integer(X), !, B = X.
true(A+B, V) :- true(A, V1), true(B, V2), V is max(V1, V2).
true(A*B, V) :- true(A, V1), true(B, V2), V is V1*V2.
true(A#B, V) :- true(A, V1), true(B, V2), V is V1 xor V2.
true(A=:=B, V) :- true(A, V1), true(B, V2), V is 1-(V1 xor V2).
true(A=<B, V) :- true(A, V1), true(B, V2), V is max(1-V1, V2).
true(A>B, V) :- true(A, V1), true(B, V2), V is V1*(1-V2).
true(~A, V) :- true(A, V1), V is 1-V1.
true(card([1], Es), V) :- maplist(true, Es, Vs), sum_list(Vs, N), ( N =:= 1 -> V = 1 ; V = 0 ).
bits([]).
bits([B|Bs]) :- member(B, [0, 1]), bits(Bs).
table(Vs, E, F, L) :- findall(Vs, ( bits(Vs), true(E, 1), true(F, 1) ), L).
/* Solutions, their number, the optimum, and what the shown constraints mean. */
wrong(Seed, What) :-
    Vs = [_, _, _], formula(3, Vs, Seed, E, S), formula(2, Vs, S, F, _), table(Vs, E, F, L),
    (   findall(Vs, ( sat(E), sat(F), labeling(Vs) ), L1), sort(L1, L2), L2 \== L, What = labeling
    ;   findall(N, ( sat(E), sat_count(F * +([1|Vs]), N) ), [N1]), \+ length(L, N1), What = count
    ;   findall(Us, ( sat(E), sat(F), copy_term(Vs, Us, Gs), maplist(call, Gs), labeling(Us) ), L3), sort(L3, L4), L4 \== L, What = shown
    ).
law(( between(1, 150, Seed), wrong(Seed, What) ), Seed-What, []).

/* What is no formula, no variable, no number. */
law(( member(E, [2, "a", foo(1), X+2, [], X=Y, ( X, Y ), a^X, card(foo, [X]), card([1], X), card([_], [X]), card([1-a], [X]), +(X), +(foo)]), error_of(sat(E), R) ), R,
    [domain_error(clpb_expr, 2), domain_error(clpb_expr, "a"), domain_error(clpb_expr, foo(1)), domain_error(clpb_expr, _+2), domain_error(clpb_expr, []), domain_error(clpb_expr, _=_), domain_error(clpb_expr, (_, _)),
     domain_error(clpb_expr, a^_), type_error(list(ground), foo), instantiation_error, instantiation_error, type_error(integer, a), instantiation_error, type_error(list, foo)]).
law(( sat(X+_), member(T, [2, foo(1)]), error_of(X = T, R) ), R, [domain_error(clpb_expr, 2), domain_error(clpb_expr, foo(1))]).
law(( member(G, [labeling(_), labeling([_|_]), labeling([2]), labeling([a]), labeling(foo), taut(foo(1), _), sat_count([], _), weighted_maximum(foo, [_], _), weighted_maximum([1], foo, _), weighted_maximum([1], [1], _),
      weighted_maximum([a], [_], _), random_labeling(_, [_]), random_labeling(a, [_]), random_labeling(1, _)]), error_of(G, R) ), R,
    [instantiation_error, instantiation_error, domain_error(clpb_variable, 2), domain_error(clpb_variable, a), type_error(list, foo), domain_error(clpb_expr, foo(1)), domain_error(clpb_expr, []), type_error(list(integer), foo),
     type_error(list(var), foo), uninstantiation_error(1), type_error(integer, a), instantiation_error, type_error(seed, a), instantiation_error]).

/* In the monotonic mode a variable is v(X). */
monotonic(G) :- set_prolog_flag(clpb_monotonic, true), ( catch(G, E, true) -> true ; E = no ), set_prolog_flag(clpb_monotonic, false), ( var(E) -> true ; E = error(F, _) -> throw(error(F, _)) ; fail ).
law(( monotonic(sat(v(X)=:=1#1)) ), X, [0]).
law(( member(G, [sat(X), sat(X=:=1), taut(X, _), sat_count(X+v(_), _)]), error_of(monotonic(G), R) ), R, [instantiation_error, instantiation_error, instantiation_error, instantiation_error]).
law(( monotonic(( sat(v(X)+v(Y)), shown([X, Y], R) )) ), R, [[A, B]-[sat(v(A)=\=v(A)*v(B)#v(B))]]).
law(( monotonic(( sat(v(X)+v(Y)), X = 0 )) ), Y, [1]).
law(( monotonic(( sat(v(X)+v(Y)), findall(X-Y, labeling([X, Y]), L) )) ), L, [[0-1, 1-0, 1-1]]).

/* The diagram instead of formulas. */
diagram(G) :- set_prolog_flag(clpb_residuals, bdd), ( G -> R = yes ; R = no ), set_prolog_flag(clpb_residuals, anf), R == yes.
law(( diagram(( sat(X#Y), copy_term([X, Y], [A, B], Gs) )) ), [A, B]-Gs, [[V, W]-[clpb:'$clpb_bdd'([node(3)-(v(V,0)->node(2);node(1)), node(1)-(v(W,1)->true;false), node(2)-(v(W,1)->false;true)])]]).
law(( diagram(( sat(+[1, Y, X]), sat(X#Y), copy_term([X, Y], [A, B], Gs) )) ), [A, B]-Gs, [[V, W]-[clpb:'$clpb_bdd'([node(3)-(v(W,0)->node(2);node(1)), node(1)-(v(V,1)->true;false), node(2)-(v(V,1)->false;true)])]]).

:- initialization(( check_laws(boolean_constraints), halt )).
