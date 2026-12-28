:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Constraints on many integers at once, and the search for solutions. */

/* says(+Goal, +Variables, -What): the variables with the goals that are left of them, or an error. */
says(G, Vs, R) :-
    catch(( call(G) -> copy_term(Vs, Ws, Gs0), maplist(plain, Gs0, Gs), R = Ws-Gs ; R = no ),
          error(E, _), R = E).
plain(G0, G) :- ( G0 = _:G -> true ; G = G0 ).
domains(G, Vs, Ds) :- ( call(G) -> maplist(fd_dom, Vs, Ds) ; Ds = no ).
law(( Vs = [X, Y, Z], member(P, [all_different, all_distinct]), member(D, [Vs ins 1..2,
     ( X in 1..2, Y in 1..2, Z in 1..3 ), ( X = 1, Y in 1..2, Z in 0..5 ), Vs = [1, 2, 1],
     Vs = [1, 2, 3], ( X in 1 \/ 3, Y in 1 \/ 3, Z in 1..4 )]), G =.. [P, [X, Y, Z]],
     domains(( D, G ), [X, Y, Z], R) ), P-R,
    [all_different-[1..2, 1..2, 1..2], all_different-[1..2, 1..2, 1..3],
     all_different-[1..1, 2..2, 0\/3..5], all_different-no, all_different-[1..1, 2..2, 3..3],
     all_different-[1\/3, 1\/3, 1..4], all_distinct-no, all_distinct-[1..2, 1..2, 3..3],
     all_distinct-[1..1, 2..2, 0\/3..5], all_distinct-no, all_distinct-[1..1, 2..2, 3..3],
     all_distinct-[1\/3, 1\/3, 2\/4]]).
law(( maplist([X, D]>>( X in D ), [A, B, C, D, E, F],
     [1 \/ 3..4, 1..2 \/ 4, 1..2 \/ 4, 1..3, 1..3, 1..6]),
     ( all_different([A, B, C, D, E, F]) -> R = yes ; R = no ),
     ( all_distinct([A, B, C, D, E, F]) -> R1 = yes ; R1 = no ) ), R-R1, [yes-no]).
law(( member(G, [all_different(_), all_different([X|_]), all_different([a]), all_distinct(_),
     all_distinct([X, a]), all_distinct([X|_]), all_different([X, Y]), all_distinct([X, Y]),
     all_different([])]), says(G, X-Y, R) ), R,
    [instantiation_error, instantiation_error, type_error(integer, a), instantiation_error,
     type_error(integer, a), instantiation_error, A-B-[all_different([A, B])],
     C-D-[all_distinct([C, D])], _-_-[]]).


% Domains may be posted before or after a global relation. Retrying
% must restore both the domains and the occurrence that watches them.
law(( all_distinct([X,Y,Z]), X in 1..2, Y in 1..2, Z in 1..4,
      fd_dom(Z, D), label([X,Y,Z]) ), D-[X,Y,Z],
    [3..4-[1,2,3], 3..4-[1,2,4], 3..4-[2,1,3], 3..4-[2,1,4]]).
law(( all_distinct([X,Y,Z]), (X in 1..2, Y in 1..2, Z in 1..2 ; [X,Y,Z] ins 1..3),
      (X=1 ; X=2), Y=3 ), [X,Z], [[1,2],[2,1]]).
law(( [X,Y] ins 1..2, all_distinct([X,Y,Z]), fd_dom(Z, Open),
      Z in 1..3, fd_dom(Z, Finite) ), Open-Finite, [(inf..sup)-(3..3)]).
law(( all_distinct([X,Y,1]), X in 1..2, Y in 1..3 ), [X,Y], [[2,3]]).
law(( [X,Y,Z] ins 1..3, all_distinct([X,Y,Z]), all_distinct([X,Y,3]) ),
    Z, [3]).
law(( [X,Y,Z] ins 1..3, all_distinct([X,Y,Z]), freeze(Z, A=awake),
      X in 1..2, var(A), Y in 1..2 ), A-Z, [awake-3]).
law(( [X,Y] ins 1..2, all_distinct([X,Y]), X=Y, label([X,Y]) ), X, []).
law(( [X,Y] ins 1..2, all_distinct([X,Y]), copy_term([X,Y], [A,B], Goals),
      X=2, maplist(call, Goals), A=1 ), [X,Y,A,B], [[2,1,1,2]]).
law(( all_distinct([X,Y,Z]), [X,Y,Z] ins 2..4, copy_term([X,Y,Z],[A,B,C]),
      garbage_collect, [A,B] ins 2..3, fd_dom(Z, D) ), [C,D], [[4,2..4]]).
law(( all_distinct([X,2]), X=2 ), X, []).
law(( X in 1..2, Y in 2..3, all_different([1,X,Y,Z]), fd_dom(Z,D) ),
    [X,Y,D], [[2,3,inf..0\/4..sup]]).
law(( [X,Y] ins 1..2, Z in -3..3, all_distinct([0,X,Y,Z]), fd_dom(Z,D) ),
    D, [-3.. -1\/3]).

% Strict inequalities and negative coefficients need integer rounding.
law((X in -4..4, 3*X+2 #< 10, fd_dom(X,D)), D, [-4..2]).
law((X in -6..12, 3+X*(-2) #>= -4, fd_dom(X,D)), D, [-6..3]).
law((X in -6..12, -3*X+2 #< 11, fd_dom(X,D)), D, [-2..12]).
law((X in 0..5, 2*X #\= 6, fd_dom(X,D)), D, [0..2\/4..5]).
law((X-X+Y #= 3, fd_var(X)), Y, [3]).
law((X-X #= 0, X=atom), no, raises(type_error(integer,atom))).
law(2*X+4*Y #= 3, X-Y, []).
law((X in 1\/4..6, Y #= X-3, fd_dom(Y,D)), D, [-2\/1..3]).
law((X in 1\/4..6, Y #= 10-X, fd_dom(Y,D)), D, [4..6\/9]).
law((Y #= 10-X, Y in 2\/5..7, fd_dom(X,D)), D, [3..5\/8]).
law((X in 1\/4, Y #= X+5, (Y=6, fail ; Y=9)), X, [4]).
law((2*X #= Y, Y in 1..13, fd_dom(X,D), fd_dom(Y,E)), [D,E], [[1..6,2..12]]).
law(([X,Y] ins -4..4, 3*X+2*Y #= 1, label([X,Y])), [X,Y], [[-1,2],[1,-1],[3,-4]]).
law(([X,Y] ins 1..8, Z #= X+Y, Z #=< 5, X #>= 2, fd_dom(Y,D), fd_dom(Z,E)),
    [D,E], [[1..3,3..5]]).
law(([X,Y] ins 0..10, X #< Y, Y #< X), no, []).
law(([X,Y] ins 1..10, X #= Y+1, Y #= X+1), no, []).
law((Y #= X+1, all_distinct([Y,A,B]), A in 1..2, B in 1..2, X in 0..2), [X,Y], [[2,3]]).
law((Y #= X-1, freeze(Y,Z=awake), X in 3..6, var(Z), X #>= 6), [Z,Y], [[awake,5]]).
law((X in 1..8, Y #= X+1, copy_term([X,Y],[A,B],Gs), maplist(call,Gs),
     garbage_collect, A=4, X=2), [B,Y], [[5,3]]).

% Call the recurrence backwards. Each table carries a smaller upper
% bound even though the chain of surrounding constraints grows.
:- table sequence_value/2.
sequence_value(1,1).
sequence_value(2,2).
sequence_value(N,V) :-
    N #>= 3, 10 #>= N+1, A #= N-1, B #= N-2,
    sequence_value(A,U), sequence_value(B,W), V #= U+W.
law(sequence_value(N,13), N, [6]).
law(sequence_value(N,12), N, []).

:- initialization(( check_laws(integer_domains), halt )).
