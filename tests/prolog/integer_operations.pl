:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Operations in integer constraints: what they mean in every direction, where they have no value, and
 * how far a relation narrows the domains. */

solutions(G, Vs, L) :- findall(Vs, ( G, label(Vs) ), L).
error_of(G, R) :- catch(( G -> R = yes ; R = no ), error(E, _), R = E).
/* The domain of X is part of Range. It may be narrower. */
within(X, Range) :- fd_set(X, S), range_to_fdset(Range, T), fdset_subset(S, T).

/* Every operation has the value that is/2 gives, whichever side is known. */
law(( member(E, [7+3, 7-9, -(5), 6*(-7), 2^3, 2^64, (-2)^3, (-2)^4, 5^0, 0^0, 0^3, 1^(-5), (-1)^(-5), (-1)^(-4), 2^(3^2),
     min(3, -4), max(3, -4), abs(-9), 7//2, -7//2, 7// -2, 7 div 2, -7 div 2, 7 div -2, 7 mod 3, -7 mod 3,
     7 mod -3, 7 rem 3, -7 rem 3, 7 rem -3, \ 5, 12/\10, 12\/10, 12 xor 10, 3<<4, 48>>3, msb(9), lsb(12), popcount(7),
     (1+1)^(4-1), abs(-3)^2, 7 mod 2^2, max(2^3, 3^2), -(2^2), - 2^2]),
     X #= E, Y is E, ( X =:= Y -> R = right ; R = X-Y ), E #= Z, ( Z == Y -> true ; R = wrong ), ( E #\= Y -> R = both ; true ) ),
    R, Rs) :- length(Rs, 45), maplist(=(right), Rs).
law(( between(-7, 7, A), member(B, [-3, -2, -1, 1, 2, 3]), member(E-V, [(X//Y)-(A//B), (X mod Y)-(A mod B), (X rem Y)-(A rem B),
     (X div Y)-(A div B), (X*Y)-(A*B)]), Z #= E, X = A, Y = B, W is V, Z \== W ), [A, B, Z], []).
law(( member(G, [2^X #= 8, 2^X #= 9, X^3 #= -8, X^3 #= 9, X^2 #= -4, X^2 #= 2, 3^X #= 243, X-X #= 1, X*0 #= 1, 0*X #= 0,
     5*X #= 35, 5*X #= 36, X+X #= 8, X // 1 #= 6, X #= Y+1-Y, X mod 1 #= 1]), ( G -> ( integer(X) -> R = X ; R = open ) ; R = no ) ), R,
    [3, no, -2, no, no, no, 5, no, no, open, 7, no, 4, 6, 1, no]).
law(( member(G-Vs, [(X^2 #= 16)-[X], (abs(X) #= 5)-[X], (X*X #= 144)-[X], (12 #= X*Y, X #> 0, Y #> 0)-[X, Y], (X // 3 #= 2)-[X],
     (X div 3 #= -2)-[X], (abs(X-3) #= 2)-[X], (max(X, 3) #= 5)-[X], (X in 0..9, X mod 4 #= 1)-[X], (X in -5..5, X rem 4 #= -1)-[X],
     (X in 1..100, X^3 #= _, X in 3..4)-[X], (X in 0..7, X /\ 5 #= 4)-[X], (X in 0..4, X xor 3 #= 1)-[X],
     (X in 0..40, 1<<X #= 1024)-[X]]), solutions(G, Vs, L) ), L,
    [[[-4], [4]], [[-5], [5]], [[-12], [12]], [[1, 12], [2, 6], [3, 4], [4, 3], [6, 2], [12, 1]], [[6], [7], [8]], [[-6], [-5], [-4]],
     [[1], [5]], [[5]], [[1], [5], [9]], [[-5], [-1]], [[3], [4]], [[4], [6]], [[2]], [[10]]]).

/* Without a value nothing holds. A divisor is never 0. */
law(( member(E, [7//0, 7 mod 0, 7 rem 0, 7 div 0, X//0, 0//0, 2^(-1), X-7//(Y-Y)]), ( _ #= E -> R = yes ; R = no ) ), R, [no, no, no, no, no, no, no, no]).
law(( member(E, [6//X, 6 mod X, 6 rem X, 6 div X]), X in -1..1, Y #= E, fd_dom(X, D), findall(X/Y, label([X]), L) ), D-L,
    [(-1\/1)-[-1/(-6), 1/6], (-1\/1)-[-1/0, 1/0], (-1\/1)-[-1/0, 1/0], (-1\/1)-[-1/(-6), 1/6]]).
law(( X in 0..3, Y in 0..3, X*Y #= Z, solutions(X //Y #= Z, [X, Y], L) ), L, [[[0, 1], [0, 2], [0, 3], [1, 1], [2, 1], [3, 1]]]).

/* Big numbers, and exponents that are out of reach without computing the power. */
law(( X #= 3^200*7, X mod 3^200 #= Y, Z #= X // 3^200, 3^U #= 3^200 ), [Y, Z, U], [[0, 7, 200]]).
law(( B is 10^30, X #> B, Y #= X-B, Y #< 3, fd_dom(Y, D), Y = 2, Z is X-B ), D-Z, [(1..2)-2]).
law(( X #= 1^(10^40), Y #= (-1)^(10^40+1), Z #= 0^(10^40), 2^U #= 2^70 ), [X, Y, Z, U], [[1, -1, 0, 70]]).
law(( X #= _^(10^10), fd_inf(X, L) ), L, [0]).

/* The same variable on several places counts as one. */
law(( member(E, [X-X, X+X-2*X, X*0, X mod X, X//X, X^0]), X in 1..5, Y #= E ), Y, [0, 0, 0, 0, 1, 1]).
law(( X in -9..9, solutions(X*X #= X, [X], L), solutions(X*X*X #= 4*X, [X], M) ), L-M, [[[0], [1]]-[[-2], [0], [2]]]).
law(( X*Y #= Y*X, X = 3, Y = 5 ), X-Y, [3-5]).
law(( [X, Y] ins 0..4, X*Y #= Z, X = Y, Z #= 9 ), X, [3]).
law(( [X, Y] ins 0..4, max(X, Y) #= 3, X = Y, label([X]) ), X, [3]).
law(( X in -3..4, 2^X #= Y, findall(X-Y, label([X]), L) ), L, [[0-1, 1-2, 2-4, 3-8, 4-16]]).

/* How narrow: each domain is within these bounds. */
law(( member(G-Ds, [(X*Y #= 12)-[X-(-12.. -1\/1..12)], (X*Y #= 12, X in 2..5)-[X-(2..4), Y-(3..6)], (X*Y #= Z, X in 2..5, Y in -3..4)-[Z-(-15..20)],
     (X*Y #= Z, X in 2..5, Y in -3..4, Z in 7..100)-[Y-(2..4), Z-(7..20)], (X*Y #= 0, X #\= 0)-[Y-0], (X^2 #= Y, Y in 3..17)-[X-(-4..4), Y-(3..16)],
     (2^X #= Y, X in 0..5)-[Y-(1..32)], (abs(X) #= Y, X in -3..10)-[Y-(0..10)], (abs(X) #= Y, Y in 2..5)-[X-(-5.. -2\/2..5)],
     (abs(X) #< 3)-[X-(-2..2)], (abs(X) #> 3)-[X-(inf.. -4\/4..sup)], (X*X #< 10)-[X-(-3..3)], (max(X, Y) #= Z, X in 0..5, Y in 3..9)-[Z-(3..9)],
     (min(X, Y) #= Z, X in 0..5, Y in 3..9)-[Z-(0..5)], (min(X, Y) #= 3, X in 0..5, Y in 3..9)-[X-(3..5)], (X mod 3 #= Y)-[Y-(0..2)],
     (X mod -3 #= Y)-[Y-(-2..0)], (X in 0..1000, X mod 7 #= 3)-[X-(3..997)], (X in -1000..1000, X rem 7 #= 0)-[X-(-994..994)],
     (X in -10..10, X // 3 #= Y)-[Y-(-3..3)], (X in -10..10, X div 3 #= Y)-[Y-(-4..3)], (X in 0..1000, Y in 1..1000, X//Y #= 5)-[X-(5..1000)],
     (X in 0..9, 2*X #= 3*Y+1)-[X-(2..8), Y-(1..5)], ([X, Y, Z] ins 0..3, X+Y+Z #= 7)-[X-(1..3), Y-(1..3), Z-(1..3)],
     (X in 0..1000, Y in 0..1000, 3*X-5*Y #= 1)-[X-(2..997), Y-(1..598)], (X in 1..5, Y #= X*X*X)-[Y-(1..125)], (Y #= X^4)-[Y-(0..sup)]]),
     G, member(V-R, Ds), \+ within(V, R) ), G-V, []).
law(( X in 0..1\/3..5, Y #= X+1, fd_dom(Y, D) ), D, [1..2\/4..6]).
law(( X in 0\/2, Y #= 2*X, fd_dom(Y, D) ), D, [0\/4]).
law(( abs(X-3) #\= 2, X in 0..10, fd_dom(X, D) ), D, [0\/2..4\/6..10]).

/* What cannot be read. */
law(( member(E, [a, 3.0, "a", foo(X), X/2, +X, sin(X), 2**3, max(1, 2, 3), [X]]), error_of(_ #= E, R) ), R,
    [domain_error(clpfd_expression, a), domain_error(clpfd_expression, 3.0), domain_error(clpfd_expression, "a"),
     domain_error(clpfd_expression, foo(_)), domain_error(clpfd_expression, _/2), domain_error(clpfd_expression, +(_)),
     domain_error(clpfd_expression, sin(_)), domain_error(clpfd_expression, 2**3), domain_error(clpfd_expression, max(1, 2, 3)),
     domain_error(clpfd_expression, [_])]).
law(( member(G, [#(X) #= 3, X #= ?(4), #(X+1) #= 3, ( X #> 2, X = a ), a in 1..2, X in 1..a, X in _, [a] ins 1..2, _ ins 1..2]), error_of(G, R) ), R,
    [yes, yes, type_error(integer, _+1), type_error(integer, a), type_error(integer, a), domain_error(clpfd_domain, 1..a), instantiation_error,
     type_error(integer, a), instantiation_error]).

/* What copy_term/3 shows, as the manual has it. */
law(( member(G-Vs, [(X #= Y+Z, X in 0..5)-[X, Y, Z], (X #> 3)-[X], (X #\= 20)-[X], (sum([X, Y, Z], #=, 100), [X, Y, Z] ins 0..sup)-[X, Y, Z]]),
     G, copy_term(Vs, Ws, Gs), sort(Gs, Sorted) ), Ws-Sorted, Answers) :-
    maplist([Vs-Gs, Vs-Sorted]>>sort(Gs, Sorted), [[A, B, C]-[clpfd:(A in 0..5), clpfd:(B+C #= A)], [D]-[clpfd:(D in 4..sup)],
        [E]-[clpfd:(E in inf..19\/21..sup)], [F, G1, H]-[clpfd:(F in 0..100), clpfd:(F+G1+H #= 100), clpfd:(G1 in 0..100), clpfd:(H in 0..100)]], Answers).
puzzle([S,E,N,D]+[M,O,R,E]=[M,O,N,E,Y]) :-
    Vars = [S,E,N,D,M,O,R,Y], Vars ins 0..9, all_different(Vars),
    S*1000+E*100+N*10+D+M*1000+O*100+R*10+E #= M*10000+O*1000+N*100+E*10+Y, M #\= 0, S #\= 0.
law(( puzzle([S,E,N,D]+[M,O,R,E]=[M,O,N,E,Y]), maplist(within, [E,N,D,R,Y], [4..7, 5..8, 2..8, 2..8, 2..8]),
     copy_term([E,N,D,R,Y], [E1,N1,D1,R1,Y1], Gs), include([_:(_ #= _)]>>true, Gs, Eqs), Eqs == [clpfd:(91*E1+D1+10*R1 #= 90*N1+Y1)],
     label([S,E,N,D]) ), [S,E,N,D,M,O,R,Y], [[9,5,6,7,1,0,8,2]]).
n_factorial(0, 1).
n_factorial(N, F) :- N #> 0, N1 #= N-1, F #= N*F1, n_factorial(N1, F1).
law(( n_factorial(47, F) ), F, [258623241511168180642964355153611979969197632389120000000000]).
law(( member(F, [1, 3, 24]), findall(N, n_factorial(N, F), Ns) ), Ns, [[0, 1], [], [4]]).

/* The divisor of the other coefficients leaves only some values, in each interval of a domain. */
law(( [X, Y] ins 0..3, Z in 0..1\/3..5, 2*X+2*Y #= Z, fd_dom(Z, D) ), D, [0\/4]).
law(( [X, Y] ins 0..3, Z #\= 4, 4*X+6*Y #= Z, fd_dom(Z, D) ), D, [0..2\/6..30]).
law(( [X, Y, Z] ins 0..10, 6*X+10*Y+15*Z #= 1 ), yes, []).
law(( [X, Y, Z] ins 0..10, 6*X+10*Y+15*Z #= 31, label([X, Y, Z]) ), [X, Y, Z], [[1, 1, 1]]).
/* A number and itself, and the least number that has a remainder at all. */
law(( X in 0..6, member(E, [X // X, X div X, X mod X, X rem X]), Y #= E, fd_dom(X, D) ), Y-D, [1-(1..6), 1-(1..6), 0-(1..6), 0-(1..6)]).
law(( X in 0..33, 0 #\= X mod (-5), fd_dom(X, D) ), D, [1..33]).
law(( X in 0..33, X mod 7 #= 5, fd_inf(X, L), fd_sup(X, H) ), L-H, [5-33]).
/* Tasks with the same start are at work together. */
law(( S in 1..4, cumulative([task(S, 2, _, 1, _), task(S, 3, _, 1, _)]), label([S]) ), S, []).

:- initialization(( check_laws(integer_operations), halt )).
