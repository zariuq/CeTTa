:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* A system can compile a constraint into arithmetic for the case that its variables are integers. In a clause it must
 * mean the same as when it is called as a term. */

c(1, X, Y) :- X #= Y+1.
c(2, X, Y) :- X-Y #= 3.
c(3, X, Y) :- X #\= Y.
c(4, X, Y) :- X #< Y*2.
c(5, X, Y) :- X+1 #> abs(Y).
c(6, X, Y) :- X #=< min(Y, 3).
c(7, X, Y) :- X #>= max(-Y, X-1).
c(8, X, Y) :- X #= 7 // Y.
c(9, X, Y) :- X #= Y mod 3.
c(10, X, Y) :- X #= Y ^ 2.
c(11, X, Y) :- X #= 2 ^ Y.
c(12, X, Y) :- X #= 5 rem Y.
c(13, X, Y) :- X #= -7 div Y.
c(14, X, Y) :- X in 1..3, Y in -1..1.
c(15, X, Y) :- X in 1..sup, Y #= X.
c(16, X, Y) :- X #= X*Y.
c(17, X, Y) :- 4 #= X*Y.
c(18, X, Y) :- X #= Y // 0.
c(19, X, Y) :- X #= Y mod (Y-2).
c(20, X, Y) :- Z #= X+Y, Z #= 4.
c(21, X, Y) :- ( X #> 1 ; Y #> 1 ), X #\= 3.
c(22, X, Y) :- \+ X #= Y.
c(23, X, Y) :- findall(Z, ( Z #= X+Y, integer(Z) ), L), length(L, N), N #>= 0.
c(24, X, Y) :- X #> 2 #<==> Y.
c(25, X, Y) :- X #= Y+a.
c(26, X, Y) :- X #> 1.5, Y #> 0.
c(27, X, Y) :- X + Y #= Y + X.
c(28, X, Y) :- 3 #= 1+2, X #= 2, Y #= X-1.
c(29, X, Y) :- X #= Y xor 5, Y #>= X /\ 1.
called(1, X, Y, X #= Y+1).
called(2, X, Y, X-Y #= 3).
called(3, X, Y, X #\= Y).
called(4, X, Y, X #< Y*2).
called(5, X, Y, X+1 #> abs(Y)).
called(6, X, Y, X #=< min(Y, 3)).
called(7, X, Y, X #>= max(-Y, X-1)).
called(8, X, Y, X #= 7 // Y).
called(9, X, Y, X #= Y mod 3).
called(10, X, Y, X #= Y ^ 2).
called(11, X, Y, X #= 2 ^ Y).
called(12, X, Y, X #= 5 rem Y).
called(13, X, Y, X #= -7 div Y).
called(14, X, Y, ( X in 1..3, Y in -1..1 )).
called(15, X, Y, ( X in 1..sup, Y #= X )).
called(16, X, Y, X #= X*Y).
called(17, X, Y, 4 #= X*Y).
called(18, X, Y, X #= Y // 0).
called(19, X, Y, X #= Y mod (Y-2)).
called(20, X, Y, ( Z #= X+Y, Z #= 4 )).
called(21, X, Y, ( ( X #> 1 ; Y #> 1 ), X #\= 3 )).
called(22, X, Y, \+ X #= Y).
called(23, _, _, true).
called(24, X, Y, X #> 2 #<==> Y).
called(25, X, Y, X #= Y+a).
called(26, X, Y, ( X #> 1.5, Y #> 0 )).
called(27, X, Y, X + Y #= Y + X).
called(28, X, Y, ( 3 #= 1+2, X #= 2, Y #= X-1 )).
called(29, X, Y, ( X #= Y xor 5, Y #>= X /\ 1 )).

/* Free variables, some with a domain, integers, and what is none. Both can be the same variable. */
argument(X, X).
argument(X, X) :- X in 0..4.
argument(_, V) :- member(V, [-2, 0, 1, 2, 3, 4, 10000000000000000000]).
argument(_, V) :- member(V, [foo, 1.0, f(x), "a"]).
arguments(X, Y) :- argument(_, X), argument(_, Y).
arguments(X, X).
arguments(X, X) :- X in 0..4.
/* The domains and, if these are small, the solutions. */
/* A power that is too large raises one of two errors. */
answers(X, Y, G, As) :- findall(A, ( catch(G, error(E, _), true), ( nonvar(E) -> functor(E, F, _), ( F == resource_error -> A = error(domain_error) ; A = error(F) ) ; known(X, Y, A) ) ), As).
known(X, Y, A) :- include(var, [X, Y], Vs), maplist(fd_dom, Vs, Ds), ( maplist(small, Vs) -> findall(X-Y, label(Vs), Ss) ; Ss = many ), term_to_atom(X/Y/Ds/Ss, A0), ( Vs == [] -> A = A0 ; A = Ds/Ss ).
small(X) :- fd_size(X, S), integer(S), S < 100.
law(( called(N, X, Y, G), N \== 23, findall(X-Y, arguments(X, Y), L), nth1(K, L, X-Y), answers(X, Y, c(N, X, Y), As), answers(X, Y, G, Bs), As \== Bs ), N/K/As/Bs, []).

/* What is awoken between two constraints sees the first one. */
order(X, Y, L) :- X #= Y+1, L = [z|_], Y #< 9.
law(( freeze(X, X > 0), order(X, 0, _) ), X, [1]).
law(( freeze(X, X > 5), order(X, 0, _) ), X, []).
law(( freeze(X, member(Z, [a, b])), order(X, 3, _) ), X-Z, [4-a, 4-b]).
/* Long computations. */
count(N, N) :- !.
count(I, N) :- J #= I+1, J #=< N, count(J, N).
factorial(0, 1).
factorial(N, F) :- N #> 0, N1 #= N-1, F #= N*F1, factorial(N1, F1).
law(count(0, 100000), yes, [yes]).
law(( factorial(20, F) ), F, [2432902008176640000]).
law(( factorial(N, 3628800) ), N, [10]).
law(( findall(N-F, ( between(0, 5, K), N = K, factorial(N, F) ), L) ), L, [[0-1, 1-1, 2-2, 3-6, 4-24, 5-120]]).

:- initialization(( check_laws(compiled_constraints), halt )).
