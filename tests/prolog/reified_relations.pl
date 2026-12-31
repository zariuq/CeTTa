:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Relations as truth values, and what connects them. */

solutions(G, Vs, L) :- findall(Vs, ( G, label(Vs) ), L).
error_of(G, R) :- catch(( G -> R = yes ; R = no ), error(E, _), R = E).
within(X, Range) :- fd_set(X, S), range_to_fdset(Range, T), fdset_subset(S, T).

/* The tables of the connectives, read in every direction. */
law(( member(F-[P, Q], [(P #/\ Q)-[P, Q], (P #\/ Q)-[P, Q], (P #\ Q)-[P, Q], (P #<==> Q)-[P, Q], (P #==> Q)-[P, Q], (P #<== Q)-[P, Q]]),
     solutions(F, [P, Q], L), solutions(F #<==> R, [P, Q, R], M), solutions(#\ F, [P, Q], N) ), L-M-N,
    [[[1,1]]-[[0,0,0],[0,1,0],[1,0,0],[1,1,1]]-[[0,0],[0,1],[1,0]], [[0,1],[1,0],[1,1]]-[[0,0,0],[0,1,1],[1,0,1],[1,1,1]]-[[0,0]],
     [[0,1],[1,0]]-[[0,0,0],[0,1,1],[1,0,1],[1,1,0]]-[[0,0],[1,1]], [[0,0],[1,1]]-[[0,0,1],[0,1,0],[1,0,0],[1,1,1]]-[[0,1],[1,0]],
     [[0,0],[0,1],[1,1]]-[[0,0,1],[0,1,1],[1,0,0],[1,1,1]]-[[1,0]], [[0,0],[1,0],[1,1]]-[[0,0,1],[0,1,0],[1,0,1],[1,1,1]]-[[0,1]]]).
law(( solutions(( #\ P #<==> Q, Q #\ R, P #\/ R ), [P, Q, R], L) ), L, [[[1, 0, 1]]]).
law(( solutions(P #\ Q #\ R, [P, Q, R], L), solutions(P #==> Q #==> R, [P, Q, R], M) ), L-M,
    [[[0,0,1],[0,1,0],[1,0,0],[1,1,1]]-[[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,1]]]).

/* A relation is decided as early as the domains allow, and the other way round it holds or its contrary. */
law(( member(G-T, [( X #= Y #<==> B, X in 0..3, Y in 4..5 )-0, ( X #= Y #<==> B, X = Y )-1, ( X #< Y #<==> B, X in 0..3, Y in 4..5 )-1,
     ( X #\= 4 #<==> B, X in 1..3 )-1, ( X in 1..5 #<==> B, X in 6..7 )-0, ( X in 1..5 #<==> B, X in 2..3 )-1, ( X+Y #= 9 #<==> B, X in 0..3, Y in 4..5 )-0,
     ( X*Y #> 20 #<==> B, X in 0..3, Y in 4..5 )-0, ( abs(X) #= -2 #<==> B )-0, ( max(X, Y) #> 3 #<==> B, X = 5 )-1, ( B #<==> X #> 3, X in 4..9 )-1]),
     G, B \== T ), G, []).
law(( member(G-Vs, [( X #= Y #<==> 1 )-[X-Y], ( X #< 3 #<==> 0 )-[X-(3..sup)], ( #\ X in -3..0\/10..80 )-[X-(inf.. -4\/1..9\/81..sup)],
     ( #\ X #= 1 )-[X-(inf..0\/2..sup)], ( X in 1..5 #<==> 0 )-[X-(inf..0\/6..sup)], ( #\ ( X #= 1 #\/ Y #= 2 ) )-[X-(inf..0\/2..sup), Y-(inf..1\/3..sup)],
     ( X #= 1 #\/ X #= 3 )-[X-(1\/3)], ( X #= 1 #\/ X #= 3 #\/ X #= 5 )-[X-(1\/3\/5)], ( X #> 3 #/\ X #< 5 )-[X-4], ( X #\= 3 #/\ Y )-[Y-1, X-(inf..2\/4..sup)],
     ( X #= 1 #==> Y #= 3, X = 1 )-[Y-3], ( X #= 1 #==> Y #= 3, Y in 4..9 )-[X-(inf..0\/2..sup)], ( X #= 1 #<== Y #= 3, Y = 3 )-[X-1],
     ( X #= 4 #<==> B, X #\= 4 )-[B-0], ( X #>= 3 #\/ Y #>= 3, X in 0..2 )-[Y-(3..sup)]]), G, member(V-W, Vs),
     \+ ( compound(W) -> within(V, W) ; V == W ) ), G-V-W, []).
law(( X in 0..3, Y in 0..3, B #<==> X+Y #= 3, C #<==> X #> Y, D #<==> B #/\ C, solutions(D #= 1, [X, Y], L) ), L, [[[2, 1], [3, 0]]]).

/* Counting with truth values, and the example of the manual about multiples. */
occurrences(Xs, N, Count) :- maplist(equals(N), Xs, Bs), sum(Bs, #=, Count).
equals(N, X, B) :- X #= N #<==> B.
law(( length(Xs, 3), Xs ins 0..1, occurrences(Xs, 4, N) ), N, [0]).
law(( occurrences([X, Y, Z], 2, 3) ), [X, Y, Z], [[2, 2, 2]]).
law(( Xs = [X, Y, _], Xs ins 0..2, occurrences(Xs, 1, 2), X #< Y, solutions(true, Xs, L) ), L, [[[0, 1, 1], [1, 2, 1]]]).
law(( findall(N, ( N mod 3 #= 0 #\/ N mod 5 #= 0, N in 0..999, indomain(N) ), Ns), sum(Ns, #=, Sum) ), Sum, [233168]).
law(( length(Ls, 5), Ls ins 0..1, sequence_inflexions(Ls, 3), label(Ls) ), Ls, [[0,1,0,1,0], [1,0,1,0,1]]).
law(( sequence_inflexions([1,2,3,3,2,1,3,0], N) ), N, [3]).
sequence_inflexions(Vs, N) :-
    variables_signature(Vs, Sigs),
    automaton(Sigs, _, Sigs, [source(s),sink(i),sink(j),sink(s)],
              [arc(s,0,s), arc(s,1,j), arc(s,2,i), arc(i,0,i), arc(i,1,j,[C+1]), arc(i,2,i), arc(j,0,j), arc(j,1,j), arc(j,2,i,[C+1])], [C], [0], [N]).
variables_signature([], []).
variables_signature([V|Vs], Sigs) :- signature(Vs, V, Sigs).
signature([], _, []).
signature([V|Vs], Prev, [S|Sigs]) :-
    V #= Prev #<==> S #= 0, Prev #< V #<==> S #= 1, Prev #> V #<==> S #= 2, signature(Vs, V, Sigs).

/* Without a value a relation is false, so its negation is true. */
law(( member(F, [X // Y #= 2, X // Y #\= 2, X mod Y #>= 0, X // Y #= X // Y, X div 0 #= 1]), Y = 0, F #<==> B, #\ F ), B, [0, 0, 0, 0, 0]).
law(( X in 0..2, Y in 0..2, solutions(#\ ( X // Y #= 1 ), [X, Y], L) ), L, [[[0,0],[0,1],[0,2],[1,0],[1,2],[2,0],[2,1]]]).
law(( Y = 0, X // Y #= 2 #\/ X #= 3 ), X, [3]).

/* What the variables get in the end, and what the goals mean that are left. */
law(( member(G-Vs, [( X #= Y #<==> B )-[X, Y, B], ( X #< Y #\/ Y #< Z )-[X, Y, Z], ( P #/\ Q #<==> R )-[P, Q, R], ( X+Y #= Z #<==> B )-[X, Y, Z, B],
     ( ( X #= 1 #\ Y #= 2 ) #<==> B )-[X, Y, B], ( X // Y #= 1 #<==> B )-[X, Y, B], ( #\ ( X #= 1 #/\ Y #= 2 ) )-[X, Y]]),
     G, copy_term(Vs, Ws, Gs), findall(Ws, ( maplist(call, Gs), Ws ins 0..2, label(Ws) ), L), findall(Vs, ( Vs ins 0..2, label(Vs) ), M), L \== M ), G, []).

/* A formula that waits is shown as it was stated, less what is decided. */
named(V, N) :- ( var(V) -> V = N ; true ).
law(( Vs = [A, B, C, X, Y],
      member(G, [B #<==> X+2 #> Y*3, ( ( X #> Y #/\ C ) #\/ Y #> X, C = 1 ), ( X #> 3 #/\ X #< 7 ) #<==> B, #\ X // Y #= 2, B #<==> #\ C, ( X #> Y #<==> C, C = 0 ),
                 ( ( B #<==> C ) #<==> A, A = 0 ), ( B #\/ C #<==> A, A = 1 ), ( list_to_fdset([1, 2, 5], S), B #<==> X in_set S ), ( X #> Y #\/ B, X #> Y #\/ 0 #/\ C #\/ B )]),
      G, copy_term(Vs, Ws, Gs), maplist(named, Ws, [a, b, c, x, y]), findall(F, ( member(clpfd:F, Gs), F \= (_ in _) ), Fs) ), Fs,
    [[b #<==> x+2 #> y*3], [x #> y #\/ y #> x], [x in 4..6 #<==> b], [#\ x // y #= 2], [b #<==> #\ c], [y #>= x], [b #\ c], [b #\/ c], [b #<==> x in 1..2\/5], [x #> y #\/ b, x #> y #\/ b]]).

/* What is no truth value. */
law(( member(G, [2 #/\ _, _ #/\ 2, a #/\ _, foo(_) #<==> _, #\ foo, _ #<==> 2, true #/\ true, _ #= a #<==> _, _ in foo #<==> _]), error_of(G, R) ), R,
    [domain_error(clpfd_reifiable_expression, 2), domain_error(clpfd_reifiable_expression, 2), domain_error(clpfd_reifiable_expression, a),
     domain_error(clpfd_reifiable_expression, foo(_)), domain_error(clpfd_reifiable_expression, foo), domain_error(clpfd_reifiable_expression, 2),
     domain_error(clpfd_reifiable_expression, true), domain_error(clpfd_expression, a), domain_error(clpfd_domain, foo)]).
law(( P #\/ _, ( P = 2 -> R = yes ; R = no ) ), R, [no]).

:- initialization(( check_laws(reified_relations), halt )).
