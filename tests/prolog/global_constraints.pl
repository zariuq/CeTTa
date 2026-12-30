:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Constraints on many variables at once. */

solutions(G, Vs, L) :- findall(Vs, ( G, label(Vs) ), L).
number_of(G, Vs, N) :- solutions(G, Vs, L), length(L, N).
error_of(G, R) :- catch(( G -> R = yes ; R = no ), error(E, _), R = E).
within(X, Range) :- fd_set(X, S), range_to_fdset(Range, T), fdset_subset(S, T).
/* What copy_term/3 shows means the same as what was posted. */
shown_again(G, Vs, L) :- findall(Ws, ( G, copy_term(Vs, Ws, Gs), maplist(call, Gs), label(Ws) ), L).

/* Sums and chains. */
law(( member(G-Vs, [( [X, Y] ins 0..3, sum([X, Y], #=, 5) )-[X, Y], ( [X, Y] ins 0..2, sum([X, X, Y], #=, 3) )-[X, Y], ( X in 0..5, sum([X, X], #=, 3) )-[X],
     ( [X, Y] ins 0..2, sum([X, Y, 1], #<, Y+2) )-[X, Y], ( [X, Y] ins -2..2, scalar_product([2, -3], [X, Y], #=, 1) )-[X, Y],
     ( [X, Y] ins 0..2, scalar_product([0, 2], [X, Y], #\=, X) )-[X, Y], ( [X, Y] ins 0..2, scalar_product([1, 2], [X, Y], #>=, X*Y+3) )-[X, Y]]), solutions(G, Vs, L) ), L,
    [[[2, 3], [3, 2]], [[1, 1]], [], [[0, 0], [0, 1], [0, 2]], [[-1, -1], [2, 1]], [[0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 2]],
     [[0, 2], [1, 2]]]).
law(( sum([], #=, X), scalar_product([], [], #=, Y), sum([X, 3], #=, Z), sum([U], #=, 7), ( sum([], #=, 1) -> R = yes ; R = no ),
      ( scalar_product([1], [_, _], #=, 5) -> R1 = yes ; R1 = no ) ), [X, Y, Z, U, R, R1], [[0, 0, 3, 7, no, no]]).
law(( length(Xs, 700), Xs ins 0..1, sum(Xs, #=, S), S #>= 699, Xs = [0|_], sum_list(Xs, T) ), S-T, [699-699]).
law(( member(R, [#<, #=<, #=, #>=, #>]), [X, Y, Z] ins 0..2, number_of(chain([X, Y, Z], R), [X, Y, Z], N) ), N, [1, 10, 3, 10, 1]).
law(( chain([X, Y, Z], #<), [X, Y, Z] ins 0..4, maplist(fd_dom, [X, Y, Z], Ds) ), Ds, [[0..2, 1..3, 2..4]]).
law(( chain([X, Y, Z], #>=), copy_term([X, Y, Z], [A, B, C], Gs), sort(Gs, S), sort([clpfd:(A #>= B), clpfd:(B #>= C)], T), ( S == T -> R = same ; R = Gs ) ), R, [same]).
law(( member(G, [chain([], #<), chain([_], #<), chain([1, 2, 4], #<), chain([1, 3, 2], #<), chain([X, _, X], #<), chain([], foo), chain([_], #\=), chain([_], _),
     chain([a], #<), chain([_|_], #<), sum([a], #=, 3), sum([_|_], #=, 3), sum(foo, #=, 3), sum([_], foo, 3), sum([_], _, 3), sum([_], #=, a), sum([_+1], #=, 3),
     scalar_product([a], [_], #=, 3), scalar_product(_, [_], #=, 3), scalar_product([_], [_], #=, 3)]), error_of(( G, ( X #= X ) ), R) ), R,
    [yes, yes, yes, no, yes, domain_error(chain_relation, foo), domain_error(chain_relation, #\=), instantiation_error, type_error(integer, a), instantiation_error,
     type_error(integer, a), instantiation_error, type_error(list, foo), domain_error(scalar_product_relation, foo), instantiation_error,
     domain_error(clpfd_expression, a), type_error(integer, _+1), type_error(integer, a), instantiation_error, instantiation_error]).

/* Lists in lexicographic order. */
law(( member(Ls, [[[X, Y], [Z, W]], [[X, Y], [Y, X]], [[X, Y], [X, Z]], [[X, X], [Y, Z]], [[X], [Y], [Z]], [[X, 1], [1, Y]], []]), term_variables(Ls, Vs), Vs ins 0..1,
     number_of(lex_chain(Ls), Vs, N), W = W ), N, [10, 3, 6, 5, 4, 3, 1]).
law(( member(Ls, [[[1, 2], [1, 3]], [[1, 2], [1, 1]], [[1, 2], [1, 2]], [[]], [[], []], [[1], [2, 3]], [[1], [1, 2]], [[1, 2], [1]], [[2], [1, 5]], [[], [1]]]),
     ( lex_chain(Ls) -> R = yes ; R = no ) ), R, [yes, no, yes, yes, yes, yes, no, no, no, no]).
law(( member(G, [lex_chain(_), lex_chain([_]), lex_chain([[_|_]]), lex_chain(foo), lex_chain([foo]), lex_chain([[a], [_]])]), error_of(G, R) ), R,
    [instantiation_error, instantiation_error, instantiation_error, type_error(list(list), foo), type_error(list, foo), type_error(integer, a)]).

/* The Nth element. */
law(( solutions(element(N, [1, 5, 3, 5], X), [N, X], L), solutions(element(N, [1, 5, 3, 5], 5), [N], M) ), L-M, [[[1, 1], [2, 5], [3, 3], [4, 5]]-[[2], [4]]]).
law(( A in 0..3, B in 5..8, element(N, [A, B], X), X in 3..5, maplist(fd_dom, [N, X], Ds), N #\= 1 ), Ds-[N, B, X], [[1..2, 3\/5]-[2, 5, 5]]).
law(( element(2, [_, B, _], X), X == B ), yes, [yes]).
law(( solutions(element(N, [3, 2, 1], N), [N], L), solutions(element(N, [N, N], X), [N, X], M) ), L-M, [[[2]]-[[1, 1], [2, 2]]]).
law(( member(G, [element(_, [], _), element(4, [1, 2, 3], _), element(_, [1, 5], 7), element(_, _, _), element(_, [_|_], _), element(a, [1], _), element(_, [1], a),
     element(_, foo, _), element(_, [a], _)]), error_of(G, R) ), R,
    [no, no, no, instantiation_error, instantiation_error, type_error(integer, a), type_error(integer, a), type_error(list, foo), type_error(integer, a)]).

/* A comparison as a term. */
law(( member(X-Y, [1-2, 2-2, 3-2]), zcompare(O, X, Y) ), O, [<, =, >]).
law(( X in 0..5, member(Y-O, [7-(<), 3-_]), zcompare(P, X, Y), ( P == O -> R = P ; var(P) -> R = open ; R = P ) ), R, [<, open]).
law(( [X, Y] ins 0..1, findall(O-X-Y, ( zcompare(O, X, Y), label([X, Y]) ), L) ), L, [[(=)-0-0, (<)-0-1, (>)-1-0, (=)-1-1]]).
law(( member(O, [<, =, >]), [X, Y] ins 0..1, zcompare(P, X, Y), P = O, label([X, Y]) ), O-X-Y, [(<)-0-1, (=)-0-0, (=)-1-1, (>)-1-0]).
law(( zcompare(O, X, X), zcompare(P, X, Y), X = Y ), O-P, [(=)-(=)]).
law(( member(G, [zcompare(foo, _, _), zcompare(_, a, 2), zcompare(_, _+1, 2)]), error_of(G, R) ), R, [no, type_error(integer, a), type_error(integer, _+1)]).
n_factorial(N, F) :- zcompare(C, N, 0), n_factorial_(C, N, F).
n_factorial_(=, _, 1).
n_factorial_(>, N, F) :- F #= F0*N, N1 #= N-1, n_factorial(N1, F0).
law(n_factorial(30, F), F, [265252859812191058636308480000000]).

/* Tables. */
law(( tuples_in([[X, Y]], [[1, 2], [1, 5], [4, 0], [4, 3]]), maplist(fd_dom, [X, Y], Ds), X = 4, fd_dom(Y, D) ), Ds-D, [[1\/4, 0\/2..3\/5]-(0\/3)]).
law(( member(Ts-Rows, [[[X, X]]-[[1, 2], [2, 1], [3, 3], [4, 4]], [[X, Y], [Y, Z]]-[[1, 2], [2, 3], [3, 4]], [[X, Y]]-[[1, 2], [1]], [[X, Y], [Z]]-[[1, 2], [3]],
     []-[], [[]]-[[]], [[1, 2]]-[[1, 2]], [[X, Y]]-[[1, 2], [1, 2]]]), term_variables(Ts, Vs), solutions(tuples_in(Ts, Rows), Vs, L), Z = Z ), L,
    [[[3], [4]], [[1, 2, 3], [2, 3, 4]], [[1, 2]], [[1, 2, 3]], [[]], [[]], [[]], [[1, 2]]]).
law(( member(G, [tuples_in([[_]], []), tuples_in([[_]], [[1, 2]]), tuples_in([[]], []), tuples_in([[1, 3]], [[1, 2]]), tuples_in([[_, _]], [[1, a]]), tuples_in([[_, _]], [[1, _]]),
     tuples_in([[_, _]], _), tuples_in([[_, a]], [[1, 2]]), tuples_in(_, [[1, 2]]), tuples_in([[_|_]], [[1, 2]]), tuples_in(foo, [[1]]), tuples_in([foo], [[1]]),
     tuples_in([[_]], foo)]), error_of(G, R) ), R,
    [no, no, no, no, type_error(integer, a), instantiation_error, instantiation_error, type_error(integer, a), instantiation_error, instantiation_error,
     type_error(list(list), foo), type_error(list, foo), type_error(list(list(integer)), foo)]).
trains([[1,2,0,1], [2,3,4,5], [2,3,0,1], [3,4,5,6], [3,4,2,3], [3,4,8,9]]).
law(( Ps = [[1,B,_,T1],[B,C,T2,T3],[C,4,T4,_]], T2 #> T1, T4 #> T3, trains(Ts), tuples_in(Ps, Ts) ), Ps, [[[1,2,0,1], [2,3,4,5], [3,4,8,9]]]).

/* Automata, with and without counters. */
two_ones(Vs) :- automaton(Vs, [source(a),sink(c)], [arc(a,0,a), arc(a,1,b), arc(b,0,a), arc(b,1,c), arc(c,0,c), arc(c,1,c)]).
law(( member(N, [0, 1, 2, 3]), length(Vs, N), solutions(two_ones(Vs), Vs, L) ), L, [[], [], [[1, 1]], [[0, 1, 1], [1, 1, 0], [1, 1, 1]]]).
law(( length(Vs, 3), two_ones(Vs), maplist(fd_dom, Vs, Ds) ), Ds, [[0..1, 1..1, 0..1]]).
law(( length(Vs, 12), number_of(two_ones(Vs), Vs, N) ), N, [3719]).
law(( solutions(automaton([X, Y], [source(a), sink(a), sink(f(1))], [arc(a,1,b), arc(a,2,b), arc(b,3,a), arc(a,1,f(1)), arc(f(1),4,a), arc(b,5,f(1))]), [X, Y], L) ), L,
    [[[1, 3], [1, 4], [1, 5], [2, 3], [2, 5]]]).
law(( automaton([X, Y], T, [X, Y], [source(a),sink(a)], [arc(a,1,a,[C+T,C]), arc(a,2,a), arc(a,3,a,[T*T,max(C, D)])], [C, D], [1, 5], [N, M]), label([X, Y]), T = T ), [X, Y, N, M],
    [[1, 1, 3, 2], [1, 2, 2, 1], [1, 3, 9, 2], [2, 1, 2, 1], [2, 2, 1, 5], [2, 3, 9, 5], [3, 1, 10, 9], [3, 2, 9, 5], [3, 3, 9, 9]]).
law(( automaton([f(A, B)], f(P, Q), [X], [source(a),sink(a)], [arc(a,1,a,[C+P*Q])], [C], [3], N), A = 2, B = 5, var(P), var(Q) ), X-N, [1-[13]]).
law(( member(G, [automaton([], [source(a),sink(c)], [arc(a,0,a)]), automaton([], [source(a),sink(a)], [arc(a,0,a)]), automaton([_], [source(a),sink(a)], []),
     automaton([_], [source(a)], [arc(a,1,a)]), automaton([_], [foo], [arc(a,1,a)]), automaton([_], [source(a),sink(a)], [arc(a,_,a)]), automaton([_], [source(a),sink(a)], [arc(a,b,a)]),
     automaton([_], [source(a),sink(a)], foo), automaton([_], _, [arc(a,1,a)]), automaton(_, [source(a),sink(a)], [arc(a,1,a)]), automaton([a], [source(a),sink(a)], [arc(a,1,a)]),
     automaton([X], _, [X], [source(a),sink(a)], [arc(a,1,a,[foo])], [_], [3], _), automaton([X], _, [X, _], [source(a),sink(a)], [arc(a,1,a)], [], [], _)]), error_of(G, R) ), R,
    [no, yes, no, no, no, instantiation_error, type_error(integer, b), type_error(list, foo), instantiation_error, instantiation_error, type_error(integer, a),
     domain_error(clpfd_expression, foo), no]).

/* How often each value occurs. */
law(( length(Vs, 3), solutions(global_cardinality(Vs, [1-2, 3-_]), Vs, L) ), L, [[[1, 1, 3], [1, 3, 1], [3, 1, 1]]]).
law(( global_cardinality([A, B, C], [1-1, 2-1, 3-1]), A in 1..2, B in 1..2 ), C, [3]).
law(( global_cardinality([X, Y, Z], [1-N, 2-M, 3-K]), [N, M] ins 0..1, X in 1..2, Y in 1..2, K #>= 1 ), Z-K, [3-1]).
law(( member(O, [[], [consistency(value)]]), [X, Y] ins 0..4, global_cardinality([X, Y, 0], [2-Y, 0-1, 4-N], O), label([X, Y]) ), [X, Y, N], [[2, 2, 0], [2, 2, 0]]).
law(( member(C-Vs, [(_)-[X, Y], (5)-[X, Y]]), global_cardinality([X, Y], [1-_, 2-_], [cost(C, [[1, 2], [3, 5]])]), label(Vs) ), X/Y/C, [1/1/4, 1/2/6, 2/1/5, 2/2/7, 2/1/5]).
law(( member(G, [global_cardinality([_], [1-1, 1-0]), global_cardinality([_], [1]), global_cardinality([_], [a-1]), global_cardinality([_], [_-1]), global_cardinality([_], [1-a]),
     global_cardinality([_], [_]), global_cardinality([_], _), global_cardinality([_], foo), global_cardinality(_, [1-1]), global_cardinality([a], [1-1]), global_cardinality([], [1-1]),
     global_cardinality([], [1-0]), global_cardinality([_], []), global_cardinality([_, _], [1-1, 2-1], _), global_cardinality([_, _], [1-1, 2-1], foo),
     global_cardinality([_, _], [1-_, 2-_], [cost(_, _)]), global_cardinality([_, _], [1-_, 2-_], [cost(_, [[1, a], [2, 3]])]), global_cardinality([_, _], [1-_, 2-_], [cost(_, [[1, 2]])])]),
     error_of(G, R) ), R,
    [domain_error(gcc_unique_key_pairs, [1-1, 1-0]), domain_error(gcc_pair, 1), type_error(integer, a), instantiation_error, type_error(integer, a), instantiation_error,
     instantiation_error, type_error(list, foo), instantiation_error, type_error(integer, a), no, yes, no, instantiation_error, type_error(list, foo), instantiation_error,
     type_error(integer, a), no]).

/* Circuits. */
law(( member(N, [0, 1, 2, 3, 4, 5]), length(Vs, N), number_of(circuit(Vs), Vs, C) ), C, [1, 1, 1, 2, 6, 24]).
law(( solutions(circuit([X, Y, Z, W]), [X, Y, Z, W], L) ), L, [[[2,3,4,1], [2,4,1,3], [3,1,4,2], [3,4,2,1], [4,1,2,3], [4,3,1,2]]]).
law(( circuit([X, Y, Z, W]), X = 2, Y = 3 ), Z-W, [4-1]).
law(( member(G, [( circuit([X, Y, _, _]), X in 1..2, Y in 1..2 ), circuit([2, 1, 3]), circuit([1, 2]), circuit([X, X]), ( circuit([X, Y, Z, _, _, _]), X in 2..3, Y in 1\/3, Z in 1..3 ),
     circuit([2, 3, 1]), circuit(_), circuit([_|_]), circuit([a]), circuit(foo)]), error_of(G, R) ), R,
    [no, no, no, no, no, yes, instantiation_error, instantiation_error, type_error(integer, a), type_error(list, foo)]).

/* Tasks. */
law(( length(Vs, 3), Vs ins 0..3, serialized(Vs, [1, 2, 3]), label(Vs) ), Vs, [[0, 1, 3], [2, 0, 3]]).
law(( member(Vs-Ds, [[X, Y]-[1, 2], [X, Y]-[0, 2], [X, Y]-[0, 0], [X, X]-[1, 1], [X, X]-[0, 1]]), Vs ins 0..2, solutions(serialized(Vs, Ds), Vs, L), length(L, N), Y = Y ), N, [4, 7, 9, 0, 3]).
law(( serialized([1, Y], [2, 2]), Y in 0..4, fd_dom(Y, D) ), D, [3..4]).
law(( member(G, [serialized([_], [-1]), serialized([_, _], [1]), serialized([_], [_]), serialized([_], [a]), serialized([], [])]), error_of(G, R) ), R,
    [no, no, instantiation_error, type_error(integer, a), yes]).
tasks_starts([task(S1,3,_,1,_), task(S2,2,_,1,_), task(S3,2,_,1,_)], [S1,S2,S3]).
law(( tasks_starts(Tasks, Ss), Ss ins 0..10, findall(Ss, ( cumulative(Tasks, [limit(2)]), label(Ss) ), L), length(L, N), L = [A, B|_] ), N/A/B, [1233/[0,0,2]/[0,0,3]]).
law(( [S, T] ins 0..1, solutions(cumulative([task(S,2,_,1,a), task(T,2,_,1,b)]), [S, T], L) ), L, [[]]).
law(( S in 0..5, cumulative([task(0,2,E,1,a), task(S,2,_,1,b)]), fd_inf(S, Low) ), E-Low, [2-2]).
law(( S in 0..3, D in -2..5, E in 0..9, cumulative([task(S,D,E,1,a)]), maplist(fd_dom, [D, E], Ds) ), Ds, [[1..5, 1..8]]).
law(( [S, T, U] ins 0..5, cumulative([task(S,3,_,1,_), task(T,3,_,1,_), task(U,2,_,2,_)], [limit(2)]), S = 0, T = 1 ), yes, [yes]).
law(( S in 0..3, member(G, [cumulative([]), cumulative([task(S,0,_,1,_)]), cumulative([task(S,1,_,-1,_)]), cumulative([task(S,1,_,2,_)]), cumulative([task(_,1,_,1,_)]),
     cumulative([task(S,_,_,1,_)]), cumulative([foo]), cumulative([_]), cumulative(_), cumulative(foo), cumulative([task(a,1,_,1,_)]), cumulative([task(S,1,_,1,_)], [limit(-1)]),
     cumulative([task(S,1,_,1,_)], [limit(_)]), cumulative([task(S,1,_,1,_)], [limit(a)]), cumulative([task(S,1,_,1,_)], [foo]), cumulative([task(S,1,_,1,_)], [limit(1), limit(2)]),
     cumulative([task(S,1,_,1,_)], foo)]), error_of(G, R) ), R,
    [yes, no, no, no, instantiation_error, instantiation_error, no, instantiation_error, instantiation_error, type_error(list, foo), type_error(integer, a), no, instantiation_error,
     type_error(integer, a), domain_error(cumulative_options_empty_or_limit, [foo]), domain_error(cumulative_options_empty_or_limit, [limit(1), limit(2)]), type_error(list, foo)]).

/* Rectangles. */
law(( member(Rs, [[r(X,2,Y,2), r(Z,2,W,2)], [r(X,1,Y,1), r(Z,2,W,1)], [r(X,1,Y,2), s(Y,1,X,2)], [r(X,W,Y,1), r(1,1,1,1)]]), term_variables(Rs, Vs), Vs ins 0..2,
     number_of(disjoint2(Rs), Vs, N), Z = Z ), N, [32, 66, 6, 23]).
law(( member(Rs, [[], [r(0,2,0,2), r(1,2,1,2)], [r(0,2,0,2), r(2,2,1,2)], [f(1,1,3,1), g(1,1,4,1)], [r(0,0,0,2), r(0,2,0,2)], [r(2,0,0,2), r(0,2,0,2)]]), ( disjoint2(Rs) -> R = yes ; R = no ) ), R,
    [yes, no, yes, yes, no, yes]).
law(( X in 0..5, Y in 0..1, disjoint2([r(0,2,0,2), r(X,2,Y,2)]), fd_dom(X, D) ), D, [2..5]).
law(( member(G, [disjoint2(_), disjoint2([_]), disjoint2([r(1,1,1,1)|_]), disjoint2(foo), disjoint2([r(a,1,1,1), r(1,1,1,1)])]), error_of(G, R) ), R,
    [instantiation_error, instantiation_error, instantiation_error, type_error(list, foo), type_error(integer, a)]).

/* The goals that are left mean the same, for each constraint. */
law(( Vs = [X, Y, Z], member(G, [sum(Vs, #=, 4), scalar_product([1, -2, 3], Vs, #=<, 1), chain(Vs, #<), lex_chain([[X, Y], [Y, Z]]), element(X, [Y, Z, 2], Z), tuples_in([Vs], [[0, 1, 2], [2, 0, 1], [1, 1, 1]]),
     two_ones(Vs), all_distinct(Vs), all_different(Vs), global_cardinality(Vs, [0-1, 1-X, 2-_]), circuit(Vs), serialized(Vs, [1, 1, 1]), ( Vs ins 0..2, cumulative([task(X,1,_,1,_), task(Y,2,_,1,_), task(Z,1,_,1,_)]) ),
     disjoint2([r(X,1,Y,2), r(Y,1,Z,1)]), ( zcompare(O, X, Y), O = (<) )]), findall(Vs, ( Vs ins 0..2, G, label(Vs) ), L), shown_again(( Vs ins 0..2, G ), Vs, M), L \== M ), G, []).

:- initialization(( check_laws(global_constraints), halt )).
