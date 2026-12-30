:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* The search for solutions: in which order they come, and how often. */

labelings(Options, G, Vs, L) :- findall(Vs, ( G, labeling(Options, Vs) ), L).
error_of(G, R) :- catch(( G -> R = yes ; R = no ), error(E, _), R = E).

law(( member(O, [[], [leftmost], [up], [step], [enum], [bisect], [ff], [ffc], [min], [max], [leftmost, up, step], [bisect, leftmost]]),
     labelings(O, X in -2.. -1\/3, [X], L) ), L, Answers) :- length(Answers, 12), maplist(=([[-2], [-1], [3]]), Answers).
law(( member(O, [[down], [down, step], [enum, down], [bisect, down], [ff, down], [max, down]]), labelings(O, X in 1..3, [X], L) ), L, Answers) :-
    length(Answers, 6), maplist(=([[3], [2], [1]]), Answers).
law(( member(O, [[], [down], [bisect, down]]), labelings(O, ( [X, Y] ins 1..3, X #< Y ), [X, Y], L) ), L,
    [[[1, 2], [1, 3], [2, 3]], [[2, 3], [1, 3], [1, 2]], [[2, 3], [1, 3], [1, 2]]]).

/* After a choice between two halves the next variable is selected anew. */
law(labelings([min], ( Y in 2..3, X in 1..3 ), [Y, X], L), L, [[[2, 1], [3, 1], [2, 2], [2, 3], [3, 2], [3, 3]]]).
law(labelings([max, down], ( Y in 1..2, X in 1..3 ), [Y, X], L), L, [[[2, 3], [1, 3], [2, 2], [2, 1], [1, 2], [1, 1]]]).
law(labelings([ff], ( X in 1..3, Y in 1..2 ), [X, Y], L), L, [[[1, 1], [2, 1], [3, 1], [1, 2], [2, 2], [3, 2]]]).
law(labelings([ffc], ( [X, Y, Z] ins 1..2, X #\= Y ), [Z, Y, X], L), L, [[[1, 1, 2], [2, 1, 2], [1, 2, 1], [2, 2, 1]]]).
law(labelings([ffc], ( [X, Y, Z] ins 1..2, Y #=< X, Y #=< Z ), [Z, X, Y], L), L, [[[1, 1, 1], [1, 2, 1], [2, 1, 1], [2, 2, 1], [2, 2, 2]]]).
law(( labelings([enum, min], ( Y in 2..3, X in 1..3 ), [Y, X], L) ), L, [[[2, 1], [3, 1], [2, 2], [3, 2], [2, 3], [3, 3]]]).

/* Objectives order the solutions, the first one foremost. */
law(labelings([max(X+Y)], [X, Y] ins 0..1, [X, Y], L), L, [[[1, 1], [0, 1], [1, 0], [0, 0]]]).
law(labelings([min(X+Y), down], [X, Y] ins 0..1, [X, Y], L), L, [[[0, 0], [1, 0], [0, 1], [1, 1]]]).
law(labelings([max(X), min(Y)], [X, Y] ins 0..1, [X, Y], L), L, [[[1, 0], [1, 1], [0, 0], [0, 1]]]).
law(labelings([min(X), ff, max(Y)], ( X in 0..2, Y in 0..1 ), [X, Y], L), L, [[[0, 1], [0, 0], [1, 1], [1, 0], [2, 1], [2, 0]]]).
law(( member(O, [max(X*X), min(X*X), max(X mod 2), min(abs(X-1)), max(0)]), labelings([O], X in -1..2, [X], L) ), L,
    [[[2], [-1], [1], [0]], [[0], [-1], [1], [2]], [[-1], [1], [0], [2]], [[1], [0], [2], [-1]], [[-1], [0], [1], [2]]]).
law(( member(O, [min(X), max(X)]), labelings([O, min(X)], X in 1..3, [X], L) ), L, [[[1], [2], [3]], [[3], [2], [1]]]).
law(( X in 0..20, Y in 0..20, 3*X+2*Y #=< 40, X+3*Y #=< 30, once(labeling([max(5*X+4*Y)], [X, Y])) ), X-Y, [10-5]).
law(( X in 0..2, findall(X, labeling([max(4 // X)], [X]), L) ), L, [[1, 2]]).
law(( X in 1..2, labeling([max(X)], [X]), fail ; true ), yes, [yes]).

/* No solution comes twice, a variable can be there twice, and integers and nothing are fine as well. */
law(( member(Vs-G, [[X, X]-(X in 1..2), [X, Y, X]-( X in 1..2, Y #= X ), [3, X]-(X in 1..2), []-true, [7]-true]), member(O, [[], [ff], [min(0)]]), labelings(O, G, Vs, L) ), L,
    [[[1, 1], [2, 2]], [[1, 1], [2, 2]], [[1, 1], [2, 2]], [[1, 1, 1], [2, 2, 2]], [[1, 1, 1], [2, 2, 2]], [[1, 1, 1], [2, 2, 2]],
     [[3, 1], [3, 2]], [[3, 1], [3, 2]], [[3, 1], [3, 2]], [[]], [[]], [[]], [[7]], [[7]], [[7]]]).
law(( X in 1\/3\/5, findall(X, indomain(X), L), indomain(4) ), L, [[1, 3, 5]]).
law(( X in 1..3, Y #> X, Y in 0..3, label([X]), fd_dom(Y, D) ), X-D, [1-(2..3), 2-(3..3)]).
/* Assigning a value changes nothing for good. */
law(( [X, Y] ins 1..3, X #\= Y, ( label([X, Y]), fail ; true ), maplist(fd_dom, [X, Y], Ds) ), Ds, [[1..3, 1..3]]).

/* The examples of the manual. */
n_queens(N, Qs) :- length(Qs, N), Qs ins 1..N, safe_queens(Qs).
safe_queens([]).
safe_queens([Q|Qs]) :- safe_queens(Qs, Q, 1), safe_queens(Qs).
safe_queens([], _, _).
safe_queens([Q|Qs], Q0, D0) :- Q0 #\= Q, abs(Q0-Q) #\= D0, D1 #= D0+1, safe_queens(Qs, Q0, D1).
law(( n_queens(6, Qs), label(Qs) ), Qs, [[2,4,6,1,3,5], [3,6,2,5,1,4], [4,1,5,2,6,3], [5,3,1,6,4,2]]).
law(( n_queens(8, Qs), once(label(Qs)) ), Qs, [[1,5,8,6,3,7,2,4]]).
law(( n_queens(12, Qs), once(labeling([ff], Qs)), msort(Qs, S), numlist(1, 12, S) ), yes, [yes]).
law(( Vs = [A, B, C, D], Vs ins 1..4, all_different(Vs), A #< B, C #< D, A #< C, findall(pair(A, B)-pair(C, D), label(Vs), Ms) ), Ms,
    [[pair(1, 2)-pair(3, 4), pair(1, 3)-pair(2, 4), pair(1, 4)-pair(2, 3)]]).
sudoku(Rows) :-
    length(Rows, 9), maplist(same_length(Rows), Rows), append(Rows, Vs), Vs ins 1..9, maplist(all_distinct, Rows), transpose(Rows, Columns),
    maplist(all_distinct, Columns), Rows = [As, Bs, Cs, Ds, Es, Fs, Gs, Hs, Is], blocks(As, Bs, Cs), blocks(Ds, Es, Fs), blocks(Gs, Hs, Is).
blocks([], [], []).
blocks([N1, N2, N3|Ns1], [N4, N5, N6|Ns2], [N7, N8, N9|Ns3]) :- all_distinct([N1, N2, N3, N4, N5, N6, N7, N8, N9]), blocks(Ns1, Ns2, Ns3).
law(( Rows = [[_,_,_,_,_,_,_,_,_], [_,_,_,_,_,3,_,8,5], [_,_,1,_,2,_,_,_,_], [_,_,_,5,_,7,_,_,_], [_,_,4,_,_,_,1,_,_],
             [_,9,_,_,_,_,_,_,_], [5,_,_,_,_,_,_,7,3], [_,_,2,_,1,_,_,_,_], [_,_,_,_,4,_,_,_,9]], sudoku(Rows) ), Rows,
    [[[9,8,7,6,5,4,3,2,1], [2,4,6,1,7,3,9,8,5], [3,5,1,9,2,8,7,4,6], [1,2,8,5,3,7,6,9,4], [6,3,4,8,9,2,1,5,7],
      [7,9,5,4,6,1,8,3,2], [5,1,9,2,8,6,4,7,3], [4,7,2,3,1,9,5,6,8], [8,6,3,7,4,5,2,1,9]]]).

/* What cannot be done. */
law(( X in 1..3, member(O, [[foo], [_], _, [ff|_], foo, [ff, ff], [ff, min], [up, down], [up, up], [step, enum], [min(foo)], [min(_)], [min(1), ff, ffc]]), error_of(labeling(O, [X]), R) ), R,
    [domain_error(labeling_option, foo), instantiation_error, instantiation_error, instantiation_error, type_error(list, foo), domain_error(nonrepeating_labeling_options, [ff, ff]),
     domain_error(consistent_labeling_options, [ff, min]), domain_error(consistent_labeling_options, [up, down]), domain_error(nonrepeating_labeling_options, [up, up]),
     domain_error(consistent_labeling_options, [step, enum]), domain_error(clpfd_expression, foo), instantiation_error, domain_error(consistent_labeling_options, [min(1), ff, ffc])]).
law(( X in 1..sup, Y in inf..3, Z in 1..2, member(G, [label(_), label([_]), label([a]), label(foo), label([1|_]), label([X]), label([Y]), indomain(_), indomain(a), indomain(X),
     labeling([min(_+Z)], [Z]), labeling([foo], [])]), error_of(G, R) ), R,
    [instantiation_error, instantiation_error, type_error(integer, a), type_error(list, foo), instantiation_error, instantiation_error, instantiation_error, instantiation_error,
     type_error(integer, a), instantiation_error, instantiation_error, domain_error(labeling_option, foo)]).

:- initialization(( check_laws(labelings), halt )).
