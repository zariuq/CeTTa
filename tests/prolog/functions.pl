% Calls that are functions: what is known goes in, the outputs are variables without a value, and there
% is one answer or none. However the answer is found, nobody may be able to see how. Each program here
% has such calls, and calls that are just not of that kind: an output that has a value already, a second
% answer, a goal that waits, an error that only backtracking meets.
:- use_module(laws).
:- use_module(library(apply)).
:- use_module(library(lists)).
:- use_module(library(prolog_wrap)).
:- discontiguous law/3.

% The answers in their order, then the error that ends the search if there is one.
all(T, Goal, L) :-
    findall(X, ( catch(Goal, error(E, _), true), ( var(E) -> X = T ; X = error(E) ) ), L).

% The first answers, up to N. The library that has such a predicate assigns arguments of terms, and a
% program that loads it may run in another way than one that does not.
up_to(N, Goal) :-
    nb_setval(left, N), call(Goal),
    nb_getval(left, K), M is K-1, nb_setval(left, M), ( M =:= 0 -> ! ; true ).

% What is noted while a goal runs, up to its first answer.
note(X) :- nb_getval(notes, L), nb_setval(notes, [X|L]).
noted(Goal, Notes) :-
    nb_setval(notes, []), ( call(Goal) -> true ; note(no) ), nb_getval(notes, L), reverse(L, Notes).

% Clauses told apart by the first argument, by a cut, by guards, by a condition, in either order
fib_first(0, 0).
fib_first(1, 1).
fib_first(N, F) :- N > 1, A is N-1, B is N-2, fib_first(A, X), fib_first(B, Y), F is X+Y.
fib_cut(N, F) :- N < 2, !, F = N.
fib_cut(N, F) :- A is N-1, B is N-2, fib_cut(A, X), fib_cut(B, Y), F is X+Y.
fib_guard(N, N) :- N < 2.
fib_guard(N, F) :- N >= 2, A is N-1, B is N-2, fib_guard(A, X), fib_guard(B, Y), F is X+Y.
fib_if(N, F) :- ( N < 2 -> F = N ; A is N-1, B is N-2, fib_if(A, X), fib_if(B, Y), F is X+Y ).
fib_last(N, F) :- N >= 2, A is N-1, B is N-2, fib_last(A, X), fib_last(B, Y), F is X+Y.
fib_last(N, N) :- N < 2.
law(( member(N, [0, 1, 2, 3, 10, 17]), fib_first(N, A), fib_cut(N, B), fib_guard(N, C), fib_if(N, D),
     fib_last(N, E) ), N-[A, B, C, D, E],
    [0-[0, 0, 0, 0, 0], 1-[1, 1, 1, 1, 1], 2-[1, 1, 1, 1, 1], 3-[2, 2, 2, 2, 2],
     10-[55, 55, 55, 55, 55], 17-[1597, 1597, 1597, 1597, 1597]]).
law(( member(P, [fib_first, fib_cut, fib_guard, fib_if, fib_last]),
     findall(F, ( member(N, [0, 1, 7, 12]), call(P, N, F) ), Fs) ), P-Fs,
    [fib_first-[0, 1, 13, 144], fib_cut-[0, 1, 13, 144], fib_guard-[0, 1, 13, 144],
     fib_if-[0, 1, 13, 144], fib_last-[0, 1, 13, 144]]).
law(( member(N, [-1, 0.0, 1.0, 1.5, 2.0, 5r2]), all(F, fib_first(N, F), A), all(F, fib_cut(N, F), B),
     all(F, fib_guard(N, F), C), all(F, fib_if(N, F), D) ), N-[A, B, C, D],
    [-1-[[], [-1], [-1], [-1]], 0.0-[[], [0.0], [0.0], [0.0]], 1.0-[[], [1.0], [1.0], [1.0]],
     1.5-[[], [1.5], [1.5], [1.5]], 2.0-[[], [1.0], [1.0], [1.0]], 5r2-[[], [2], [2], [2]]]).

ackermann(0, N, R) :- !, R is N+1.
ackermann(M, 0, R) :- !, M1 is M-1, ackermann(M1, 1, R).
ackermann(M, N, R) :- N1 is N-1, ackermann(M, N1, R1), M1 is M-1, ackermann(M1, R1, R).
law(( ackermann(1, 5, A), ackermann(2, 6, B), ackermann(3, 4, C) ), [A, B, C], [[7, 15, 125]]).

gcd_(X, 0, G) :- G = X.
gcd_(X, Y, G) :- Y > 0, Z is X mod Y, gcd_(Y, Z, G).
law(( member(X-Y, [12-18, 17-5, 0-7, 7-0, 1836311903-1134903170]), gcd_(X, Y, G) ), G, [6, 1, 7, 7, 1]).

% Two predicates that call each other, and a test without an output
even(0) :- !.
even(N) :- N > 0, M is N-1, odd(M).
odd(N) :- N > 0, M is N-1, even(M).
law(( member(N, [0, 1, 6, 7]), ( even(N) -> A = yes ; A = no ), ( odd(N) -> B = yes ; B = no ) ), N-A-B,
    [0-yes-no, 1-no-yes, 6-yes-no, 7-no-yes]).

% Steps until 1 is reached, and the highest number on the way: two outputs
collatz(1, S, H) :- !, S = 0, H = 1.
collatz(N, S, H) :-
    ( N mod 2 =:= 0 -> M is N//2 ; M is 3*N+1 ),
    collatz(M, S0, H0), S is S0+1, H is max(N, H0).
law(( member(N, [1, 2, 7, 27, 97, 871]), collatz(N, S, H) ), S-H,
    [0-1, 1-2, 16-52, 111-9232, 118-9232, 178-190996]).

% The output is known first and used by the rest of the body
prime(2) :- !.
prime(N) :- N > 2, N mod 2 =\= 0, \+ divisor(N, 3).
divisor(N, D) :- N mod D =:= 0, !.
divisor(N, D) :- D*D < N, E is D+2, divisor(N, E).
primes(N, M, []) :- N > M, !.
primes(N, M, L) :- ( prime(N) -> L = [N|L0] ; L = L0 ), N1 is N+1, primes(N1, M, L0).
law(primes(1, 60, L), L, [[2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]]).

% A clause that no test excludes stands behind all others, or before them
sign_of(N, S) :- N > 0, !, S = plus.
sign_of(0, S) :- !, S = zero.
sign_of(_, minus).
law(( member(N, [5, 0, -3, 0.0, 0.5, -1r2]), all(S, sign_of(N, S), Ss) ), N-Ss,
    [5-[plus], 0-[zero], -3-[minus], 0.0-[minus], 0.5-[plus], -1r2-[minus]]).
some_first(_, any).
some_first(1, one).
some_first(N, big) :- N > 9.
law(( member(N, [1, 5, 10]), all(S, some_first(N, S), Ss) ), N-Ss,
    [1-[any, one], 5-[any], 10-[any, big]]).

% The second argument, or a part of the first, decides
by_second(X, a, Y) :- Y = f(X).
by_second(X, b, Y) :- Y = g(X).
by_second(X, b, Y) :- Y = h(X).
law(( member(K, [a, b, c]), all(Y, by_second(1, K, Y), Ys) ), K-Ys, [a-[f(1)], b-[g(1), h(1)], c-[]]).
by_part(p(q(a)), 1).
by_part(p(q(b)), 2).
by_part(p(r), 3).
by_part(p(q(X)), 4) :- X \== a, X \== b.
law(( member(T, [p(q(a)), p(q(b)), p(q(c)), p(r), p(s), q]), all(Y, by_part(T, Y), Ys) ), T-Ys,
    [p(q(a))-[1], p(q(b))-[2], p(q(c))-[4], p(r)-[3], p(s)-[], q-[]]).
same_two(X, X, yes) :- !.
same_two(_, _, no).
law(( member(X-Y, [1-1, 1-1.0, f(a, [b])-f(a, [b]), f(a)-f(b), "ab"-"ab", "ab"-ab, 3.0-3.0]),
     same_two(X, Y, R) ), R, [yes, no, yes, no, yes, no, yes]).

% Constants of every kind stand in the first place
which(1, integer).
which(1.0, float).
which("1", string).
which('1', atom).
which(1r3, rational).
which([], empty_list).
which('[]', brackets).
which(-1, negative).
which(18446744073709551616, large).
which(-9223372036854775808, least).
which(f(_), one_argument).
which(f(_, _), two_arguments).
which([_|_], list).
which(0.0, zero).
which(-0.0, negative_zero).
which(f, name).
law(( member(X, [1, 1.0, "1", '1', 1r3, [], '[]', -1, 18446744073709551616, -9223372036854775808, f(a),
     f(a, b), [a], "a", 0.0, -0.0, 0, f, g(a), 2r6, 9223372036854775808]),
     findall(K, which(X, K), Ks) ), Ks,
    [[integer], [float], [string], [atom], [rational], [empty_list], [brackets], [negative], [large],
     [least], [one_argument], [two_arguments], [list], [], [zero], [negative_zero], [], [name], [],
     [rational], []]).
law(findall(K, which(_, K), Ks), Ks,
    [[integer, float, string, atom, rational, empty_list, brackets, negative, large, least,
     one_argument, two_arguments, list, zero, negative_zero, name]]).
law(( findall(X, which(X, zero), A), findall(X, which(X, least), B),
     findall(X, which(X, list), C) ), [A, B, C], [[[0.0], [-9223372036854775808], [[_|_]]]]).

% Results at the edge of 63 and 64 bits, beyond it, and back again
fact(0, 1) :- !.
fact(N, F) :- M is N-1, fact(M, G), F is N*G.
law(( member(N, [12, 13, 20, 21, 25]), fact(N, F) ), F,
    [479001600, 6227020800, 2432902008176640000, 51090942171709440000, 15511210043330985984000000]).
fib_pair(0, 0, 1) :- !.
fib_pair(N, A, B) :- M is N-1, fib_pair(M, A0, B0), A = B0, B is A0+B0.
law(( member(N, [46, 47, 91, 92, 93, 94]), fib_pair(N, A, B) ), A-B,
    [1836311903-2971215073, 2971215073-4807526976, 4660046610375530309-7540113804746346429,
     7540113804746346429-12200160415121876738, 12200160415121876738-19740274219868223167,
     19740274219868223167-31940434634990099905]).
doubled(0, X, X).
doubled(N, X, Y) :- N > 0, M is N-1, X2 is X+X, doubled(M, X2, Y).
law(( member(N, [30, 31, 32, 61, 62, 63, 64, 65]), doubled(N, 1, X), doubled(N, -1, Y) ), X/Y,
    [1073741824/ -1073741824, 2147483648/ -2147483648, 4294967296/ -4294967296,
     2305843009213693952/ -2305843009213693952, 4611686018427387904/ -4611686018427387904,
     9223372036854775808/ -9223372036854775808, 18446744073709551616/ -18446744073709551616,
     36893488147419103232/ -36893488147419103232]).
plus_times(0, _, X, X) :- !.
plus_times(N, D, X, Y) :- M is N-1, X1 is X+D, plus_times(M, D, X1, Y).
law(( plus_times(5, 1, 9223372036854775804, A), plus_times(4, -1, A, B),
     plus_times(5, -1, -9223372036854775806, C), plus_times(4, 1, C, D),
     plus_times(3, 9223372036854775807, 9223372036854775807, E),
     plus_times(4, -9223372036854775807, E, F) ), [A, B, C, D, E, F],
    [[9223372036854775809, 9223372036854775805, -9223372036854775811, -9223372036854775807,
     36893488147419103228, 0]]).
square_times(0, X, X) :- !.
square_times(N, X, Y) :- M is N-1, Z is X*X, square_times(M, Z, Y).
law(( member(X, [3037000499, 3037000500, -3037000499, -3037000500, 4294967295, 4294967296]),
     square_times(1, X, Y) ), Y,
    [9223372030926249001, 9223372037000250000, 9223372030926249001, 9223372037000250000,
     18446744065119617025, 18446744073709551616]).
law(( square_times(6, 2, A), square_times(7, 2, B), square_times(5, -2, C) ), [A, B, C],
    [[18446744073709551616, 340282366920938463463374607431768211456, 4294967296]]).

% One step from the least and the greatest number of a machine word
one_step(neg, X, _, Z) :- Z is -X.
one_step(abs, X, _, Z) :- Z is abs(X).
one_step(add, X, Y, Z) :- Z is X+Y.
one_step(sub, X, Y, Z) :- Z is X-Y.
one_step(mul, X, Y, Z) :- Z is X*Y.
one_step(div, X, Y, Z) :- Z is X//Y.
one_step(floor, X, Y, Z) :- Z is X div Y.
one_step(rem, X, Y, Z) :- Z is X rem Y.
one_step(mod, X, Y, Z) :- Z is X mod Y.
one_step(gcd, X, Y, Z) :- Z is gcd(X, Y).
one_step(max, X, Y, Z) :- Z is max(X, Y).
one_step(or, X, Y, Z) :- Z is X\/Y.
one_step(xor, X, Y, Z) :- Z is X xor Y.
one_step(not, X, _, Z) :- Z is \X.
law(( member(K, [neg, abs, add, sub, mul, div, floor, rem, mod, gcd, max, or, xor, not]),
     one_step(K, -9223372036854775808, -1, Z) ), K-Z,
    [neg-9223372036854775808, abs-9223372036854775808, add- -9223372036854775809,
     sub- -9223372036854775807, mul-9223372036854775808, (div)-9223372036854775808,
     floor-9223372036854775808, (rem)-0, (mod)-0, gcd-1, max- -1, or- -1, (xor)-9223372036854775807,
     not-9223372036854775807]).
law(( member(K, [neg, abs, add, sub, mul, div, floor, rem, mod, gcd, max, or, xor, not]),
     one_step(K, 9223372036854775807, -1, Z) ), K-Z,
    [neg- -9223372036854775807, abs-9223372036854775807, add-9223372036854775806,
     sub-9223372036854775808, mul- -9223372036854775807, (div)- -9223372036854775807,
     floor- -9223372036854775807, (rem)-0, (mod)-0, gcd-1, max-9223372036854775807, or- -1,
     (xor)- -9223372036854775808, not- -9223372036854775808]).
law(( member(K, [add, sub, mul, div, floor, rem, mod, gcd, max]),
     one_step(K, 18446744073709551616, -9223372036854775808, Z) ), K-Z,
    [add-9223372036854775808, sub-27670116110564327424, mul- -170141183460469231731687303715884105728,
     (div)- -2, floor- -2, (rem)-0, (mod)-0, gcd-9223372036854775808, max-18446744073709551616]).
law(( member(K, [add, sub, mul, div, floor, rem, mod]),
     one_step(K, 4611686018427387904, 4611686018427387904, Z) ), K-Z,
    [add-9223372036854775808, sub-0, mul-21267647932558653966460912964485513216, (div)-1, floor-1,
     (rem)-0, (mod)-0]).
shifted(X, N, Y) :- Y is X<<N.
unshifted(X, N, Y) :- Y is X>>N.
law(( member(X-N, [1-61, 1-62, 1-63, 1-64, -1-62, -1-63, -1-64, 3-61, 3-62, 5-0, 5-(-1)]),
     shifted(X, N, Y) ), Y,
    [2305843009213693952, 4611686018427387904, 9223372036854775808, 18446744073709551616,
     -4611686018427387904, -9223372036854775808, -18446744073709551616, 6917529027641081856,
     13835058055282163712, 5, 2]).
law(( member(X-N, [-1-1, -8-1, -9223372036854775808-63, 9223372036854775807-62, 5-64, -5-64, 5-1000,
     -5-1000, 5-(-1), 18446744073709551616-64]), unshifted(X, N, Y) ), Y,
    [-1, -4, -1, 1, 0, -1, 0, -1, 10, 1]).
power(X, N, Y) :- Y is X^N.
law(( member(X-N, [2-62, 2-63, 2-64, -2-63, -2-64, 10-18, 10-19, 0-0, 1-(-5), -1-(-5), 7-1, 3-40]),
     power(X, N, Y) ), Y,
    [4611686018427387904, 9223372036854775808, 18446744073709551616, -9223372036854775808,
     18446744073709551616, 1000000000000000000, 10000000000000000000, 1, 1, -1, 7,
     12157665459056928801]).

% The number between is large, the result is small
middle(X, Y, Z, M) :- M is (X+Y+Z)//3.
law(( middle(9223372036854775807, 9223372036854775806, 9223372036854775805, A),
     middle(-9223372036854775808, 9223372036854775807, 1, B) ), [A, B], [[9223372036854775806, 0]]).
product_mod(X, Y, M, Z) :- Z is X*Y mod M.
law(product_mod(9223372036854775806, 9223372036854775805, 9223372036854775807, Z), Z, [2]).
power_mod(_, 0, _, 1) :- !.
power_mod(B, E, M, R) :-
    H is E//2, power_mod(B, H, M, R0), S is R0*R0 mod M,
    ( E mod 2 =:= 0 -> R = S ; R is S*B mod M ).
law(( power_mod(3, 1000, 1000000007, A), power_mod(2, 9223372036854775806, 9223372036854775807, B),
     power_mod(7, 100, 18446744073709551557, C) ), [A, B, C], [[56888193, 64, 6708427641812857077]]).

% Division and remainder by the signs of the numbers
divided(X, Y, [A, B, C, D]) :- A is X//Y, B is X rem Y, C is X div Y, D is X mod Y.
law(( member(X-Y, [7-2, -7-2, 7-(-2), -7-(-2), 6-3, -6-3, 0-5, 0-(-5)]), divided(X, Y, L) ), L,
    [[3, 1, 3, 1], [-3, -1, -4, 1], [-3, 1, -4, -1], [3, -1, 3, -1], [2, 0, 2, 0], [-2, 0, -2, 0],
     [0, 0, 0, 0], [0, 0, 0, 0]]).
quotient(X, Y, Z) :- Z is X/Y.
law(( member(X-Y, [6-3, 7-2, -7-2, 6.0-3, 1-3, 9223372036854775807-1, 9223372036854775807-2,
     18446744073709551616-2, 18446744073709551617-2, 1r3-2, 0-7]), quotient(X, Y, Z) ), Z,
    [2, 3.5, -3.5, 2.0, 0.3333333333333333, 9223372036854775807, 4611686018427388000.0,
     9223372036854775808, 9223372036854776000.0, 1r6, 0]).

% Comparisons of numbers of different kinds and sizes
compared(X, Y, less) :- X < Y.
compared(X, Y, equal) :- X =:= Y.
compared(X, Y, greater) :- X > Y.
law(( member(X-Y, [1-1.0, 1-1r2, 9007199254740993-9007199254740992.0,
     9223372036854775807-9.223372036854775807e18, 9223372036854775807-9223372036854775808,
     18446744073709551616-1.0Inf, -1-18446744073709551615, 0-(-0.0), 0.5-1r2, 1r3-0.3333]),
     all(R, compared(X, Y, R), Rs) ), X-Y-Rs,
    [1-1.0-[equal], 1-1r2-[greater], 9007199254740993-9007199254740992.0-[equal],
     9223372036854775807-9223372036854776000.0-[equal], 9223372036854775807-9223372036854775808-[less],
     18446744073709551616-1.0Inf-[less], -1-18446744073709551615-[less], 0- -0.0-[equal],
     0.5-1r2-[equal], 1r3-0.3333-[greater]]).
law(( X is nan, all(R, compared(X, X, R), A), all(R, compared(1, X, R), B),
     all(R, compared(X, 1.0, R), C) ), [A, B, C], [[[], [], []]]).
least([X], X) :- !.
least([X|Xs], M) :- least(Xs, N), M is min(X, N).
greatest([X], X) :- !.
greatest([X|Xs], M) :- greatest(Xs, N), M is max(X, N).
law(( member(L, [[3, 1, 2], [1, 1.0], [1.0, 1], [2r3, 0.5, 1],
     [9223372036854775807, 9223372036854775808], [5]]), least(L, A), greatest(L, B) ), A-B,
    [1-3, 1.0-1.0, 1.0-1.0, 0.5-1, 9223372036854775807-9223372036854775808, 5-5]).

% Numbers of every kind as inputs
summed([], 0).
summed([X|Xs], S) :- summed(Xs, S0), S is S0+X.
law(( member(L, [[1, 2, 3], [1, 2.5], [1r3, 2r3], [1r3, 1r6], [0.1, 0.2, 0.3], [9223372036854775807, 1],
     [18446744073709551616, -18446744073709551616], ["a", 1], [[5], 1], []]), summed(L, S) ), S,
    [6, 3.5, 1, 1r2, 0.6, 9223372036854775808, 0, 98, 6, 0]).
summed(L, S0, S) :- ( L = [X|Xs] -> S1 is S0+X, summed(Xs, S1, S) ; S = S0 ).
law(( member(L, [[1, 2, 3], [0.1, 0.2, 0.3], [1r2, 1r2], [1.0e16, 1.0, -1.0e16],
     [1.0e16, -1.0e16, 1.0]]), summed(L, 0, S) ), S, [6, 0.6000000000000001, 1, 0.0, 1.0]).
mean(L, M) :- mean(L, 0, 0, M).
mean([], N, S, M) :- M is S/N.
mean([X|Xs], N0, S0, M) :- N is N0+1, S is S0+X, mean(Xs, N, S, M).
law(( member(L, [[1, 2, 3], [1, 2], [1.5, 2.5], [1r3, 1r3]]), mean(L, M) ), M, [2, 1.5, 2.0, 1r3]).
newton(X, R) :- newton(20, X, X, R).
newton(0, _, R, R) :- !.
newton(N, X, R0, R) :- M is N-1, R1 is (R0+X/R0)/2, newton(M, X, R1, R).
law(( newton(2.0, A), newton(9.0, B) ), [A, B], [[1.414213562373095, 3.0]]).
rounded(X, [A, B, C, D, E, F]) :-
    A is integer(X), B is truncate(X), C is round(X), D is ceiling(X), E is floor(X), F is sign(X).
law(( member(X, [2.5, -2.5, 3.5, 0.49999, 1.0e20, 7, 5r2, -5r2, -0.0]), rounded(X, L) ), L,
    [[3, 2, 3, 3, 2, 1.0], [-3, -2, -3, -2, -3, -1.0], [4, 3, 4, 4, 3, 1.0], [0, 0, 0, 1, 0, 1.0],
     [100000000000000000000, 100000000000000000000, 100000000000000000000, 100000000000000000000,
     100000000000000000000, 1.0], [7, 7, 7, 7, 7, 1], [3, 2, 3, 3, 2, 1], [-3, -2, -3, -2, -3, -1],
     [0, 0, 0, 0, 0, 0.0]]).
one_of_two(max, X, Y, Z) :- Z is max(X, Y).
one_of_two(min, X, Y, Z) :- Z is min(X, Y).
law(( member(X-Y, [1-2, 1-1.0, 1.0-1, -0.0-0, 0-0.0, 1r2-0.5, 0.5-1r2]), one_of_two(max, X, Y, A),
     one_of_two(min, X, Y, B) ), A-B, [2-1, 1.0-1.0, 1.0-1.0, 0- -0.0, 0.0-0.0, 0.5-0.5, 0.5-0.5]).
constants([A, B, C]) :- A is pi, B is e, C is inf.
law(constants(L), L, [[3.141592653589793, 2.718281828459045, 1.0Inf]]).
law(( member(E, [3+4, 2*(3+4), foo, 1+a, "ab", max(1, 2)]), all(Y, one_step(add, E, 1, Y), L) ), E-L,
    [3+4-[8], 2*(3+4)-[15], foo-[error(type_error(evaluable, foo/0))],
     1+a-[error(type_error(evaluable, a/0))], "ab"-[error(type_error(character, "ab"))],
     max(1, 2)-[3]]).

% The flags hold when the call runs
half(X, Y) :- Y is X/2.
with_flag(F, V, G) :-
    current_prolog_flag(F, V0),
    setup_call_cleanup(set_prolog_flag(F, V), once(G), set_prolog_flag(F, V0)).
law(( half(4, A), half(5, B), with_flag(iso, true, ( half(4, C), half(5, D) )),
     half(4, E) ), [A, B, C, D, E], [[2, 2.5, 2.0, 2.5, 2]]).
law(( half(5, A), with_flag(prefer_rationals, true, half(5, B)), half(5, C) ), [A, B, C],
    [[2.5, 5r2, 2.5]]).
inverse(X, Y) :- Y is 1/X.
law(( all(Y, inverse(0.0, Y), A), with_flag(float_zero_div, infinity, all(Y, inverse(0.0, Y), B)),
     all(Y, inverse(0.0, Y), C) ), [A, B, C],
    [[[error(evaluation_error(zero_divisor))], [1.0Inf], [error(evaluation_error(zero_divisor))]]]).
raised(X, Y) :- Y is 10.0**X.
law(( all(Y, raised(400, Y), A), with_flag(float_overflow, infinity, all(Y, raised(400, Y), B)),
     all(Y, raised(400, Y), C) ), [A, B, C],
    [[[error(evaluation_error(float_overflow))], [1.0Inf], [error(evaluation_error(float_overflow))]]]).
tied(X, Y) :- X = f(Y).
law(( Y = T, with_flag(occurs_check, true, ( tied(T, Y) -> A = yes ; A = no )),
     with_flag(occurs_check, error, all(Z, tied(Z, Z), B)) ), A-B, [no-[error(occurs_check(A, f(A)))]]).

% Lists: one output or two, elements of every kind, elements that have no value
joined([], L, L).
joined([X|Xs], L, [X|Ys]) :- joined(Xs, L, Ys).
law(( member(A-B, [[]-[], [1]-[], []-[1], [1, 2.0, "s"]-[1r3, a], [[1], f(x)]-[[]], [a|b]-[c]]),
     all(L, joined(A, B, L), Ls) ), Ls,
    [[[]], [[1]], [[1]], [[1, 2.0, "s", 1r3, a]], [[[1], f(x), []]], []]).
law(( joined([X, Y], [Z, X], L), L == [X, Y, Z, X], X = 1 ), L, [[1, _, _, 1]]).
law(( joined([1, 2], T, L), T = [3] ), L, [[1, 2, 3]]).
law(( joined([1|T], [9], L), length(L, 4), ! ), T-L, [[A, B]-[1, A, B, 9]]).
law(( up_to(3, joined(T, [9], L)) ), T-L, [[]-[9], [A]-[A, 9], [B, C]-[B, C, 9]]).
law(( member(L, [[1, 2], [], [1|_]]), all(A-B, up_to(4, joined(A, B, L)), As) ), L-As,
    [[1, 2]-[[]-[1, 2], [1]-[2], [1, 2]-[]], []-[[]-[]],
     [1|_]-[[]-[1|_], [1]-_, [1, _]-_, [1, _, _]-_]]).
law(( member(A-L, [[1]-[1, 2], [1, 2]-[1], [2]-[1, 2], []-[1], [1.0]-[1, 2], [_X]-[_Y, 2]]),
     all(B, joined(A, B, L), Bs) ), A-L-Bs,
    [[1]-[1, 2]-[[2]], [1, 2]-[1]-[], [2]-[1, 2]-[], []-[1]-[[1]], [1.0]-[1, 2]-[], [_]-[_, 2]-[[2]]]).
law(( member(B-L, [[2]-[1, 2], []-[1, 2], [1]-[1, 2], [_X]-[1, 2]]),
     all(A, joined(A, B, L), As) ), B-L-As,
    [[2]-[1, 2]-[[1]], []-[1, 2]-[[1, 2]], [1]-[1, 2]-[], [_]-[1, 2]-[[1]]]).
law(( member(L, [[1, 2, 3], [1, 2], [1, 2, 4], [1, 2|3], _]), all(L, joined([1, 2], [3], L), Ls) ), Ls,
    [[[1, 2, 3]], [], [], [], [[1, 2, 3]]]).

turned(L, R) :- turned(L, [], R).
turned([], R, R).
turned([X|Xs], R0, R) :- turned(Xs, [X|R0], R).
law(( member(L, [[], [1, "b", c(3), 4.0, []], [[1, 2], [3]]]), turned(L, R) ), R,
    [[], [[], 4.0, c(3), "b", 1], [[3], [1, 2]]]).
law(( turned([A, B, A], R), R = [1|_], B = 2 ), R, [[1, 2, 1]]).
law(( all(R, turned([1, 2|x], R), A), all(L, up_to(2, turned([1|L], R)), B) ), A-B, [[]-[[], [_]]]).

counted([], 0).
counted([_|T], N) :- counted(T, M), N is M+1.
law(( member(L, [[], [a, b], [_, _, _], [[]], [a|b]]), all(N, counted(L, N), Ns) ), Ns,
    [[0], [2], [3], [1], []]).
law(( counted([a, b|T], 3) -> true ), T, [[_]]).

parted([], _, [], []).
parted([X|Xs], P, [X|L], G) :- X =< P, !, parted(Xs, P, L, G).
parted([X|Xs], P, L, [X|G]) :- parted(Xs, P, L, G).
law(( member(L-P, [[3, 1, 4, 1, 5]-3, []-0, [1.5, 1, 1r2]-1, [18446744073709551616, 1]-2]),
     parted(L, P, A, B) ), A-B, [[3, 1, 1]-[4, 5], []-[], [1, 1r2]-[1.5], [1]-[18446744073709551616]]).
sorted([], []).
sorted([P|Xs], S) :- parted(Xs, P, L, G), sorted(L, L1), sorted(G, G1), joined(L1, [P|G1], S).
law(( member(L, [[3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5], [2, 1.5, 1r3, -7, 3.0], []]), sorted(L, S) ), S,
    [[1, 1, 2, 3, 3, 4, 5, 5, 5, 6, 9], [-7, 1r3, 1.5, 2, 3.0], []]).
law(( numlist(1, 300, L0), findall(K, ( member(X, L0), K is X*7919 mod 1009 ), L), sorted(L, S),
     msort(L, M), ( S == M -> R = same ; R = other ) ), R, [same]).

% Merge sort: halves are two outputs, and the order is a test on terms of any kind
halves([], [], []).
halves([X], [X], []) :- !.
halves([X, Y|Zs], [X|Xs], [Y|Ys]) :- halves(Zs, Xs, Ys).
merged([], L, L) :- !.
merged(L, [], L) :- !.
merged([X|Xs], [Y|Ys], [X|Zs]) :- X @=< Y, !, merged(Xs, [Y|Ys], Zs).
merged([X|Xs], [Y|Ys], [Y|Zs]) :- merged([X|Xs], Ys, Zs).
ordered([], []) :- !.
ordered([X], [X]) :- !.
ordered(L, S) :- halves(L, A, B), ordered(A, A1), ordered(B, B1), merged(A1, B1, S).
law(( member(L, [[c, a, b], [f(2), "x", 1.0, 1, z, f(1), g, [], [a], 1r2], [b, b, a]]),
     ordered(L, S) ), S, [[a, b, c], [1r2, 1.0, 1, "x", [], g, z, f(1), f(2), [a]], [a, b, b]]).

nth(1, [X|_], X) :- !.
nth(N, [_|T], X) :- N > 1, M is N-1, nth(M, T, X).
law(( member(N, [0, 1, 3, 4, 2.0]), all(X, nth(N, [a, B, f(B)], X), Xs) ), N-Xs,
    [0-[], 1-[a], 3-[f(_)], 4-[], 2.0-[]]).
final([X], X) :- !.
final([_|T], X) :- final(T, X).
law(( member(L, [[1], [1, 2, f(_A)], [], [1|_]]), all(X, up_to(2, final(L, X)), Xs) ), L-Xs,
    [[1]-[1], [1, 2, f(_)]-[f(_)], []-[], [1|_]-[1]]).
zipped([], [], []).
zipped([X|Xs], [Y|Ys], [X-Y|Zs]) :- zipped(Xs, Ys, Zs).
law(( zipped([1, 2], [a, b], A), zipped(X, Y, [1-a, 2-b]), all(Z, zipped([1], [a, b], Z), B),
     zipped([P, Q], [Q, P], C) ), [A, X, Y, B, C]-[P, Q],
    [[[1-a, 2-b], [1, 2], [a, b], [], [A-B, B-A]]-[A, B]]).
runs([], []).
runs([X|Xs], [X*N|Rs]) :- same_run(Xs, X, 1, N, Ys), runs(Ys, Rs).
same_run([Y|Ys], X, N0, N, Zs) :- Y == X, !, N1 is N0+1, same_run(Ys, X, N1, N, Zs).
same_run(Ys, _, N, N, Ys).
law(( member(L, [[a, a, b, c, c, c], [1, 1.0, 1], [A, A, _B], []]), runs(L, R) ), R,
    [[a*2, b*1, c*3], [1*1, 1.0*1, 1*1], [_*2, _*1], []]).
without([], _, []).
without([X|Xs], Y, Zs) :- ( X == Y -> Zs = Zs0 ; Zs = [X|Zs0] ), without(Xs, Y, Zs0).
each_once([], []).
each_once([X|Xs], [X|Ys]) :- without(Xs, X, Zs), each_once(Zs, Ys).
law(( member(L, [[1, 2, 1, 3, 2], [a, "a", a], [X, _Y, X]]), each_once(L, S) ), S,
    [[1, 2, 3], [a, "a"], [_, _]]).
law(( without([X, b, Y, c], b, L), L == [X, Y, c], X = 1, Y = 2 ), L, [[1, 2, c]]).

% Trees and terms
put(nil, K, V, t(nil, K, V, nil)).
put(t(L, K0, V0, R), K, V, T) :-
    compare(O, K, K0),
    (   O = (=) -> T = t(L, K0, V, R)
    ;   O = (<) -> put(L, K, V, L1), T = t(L1, K0, V0, R)
    ;   put(R, K, V, R1), T = t(L, K0, V0, R1)
    ).
got(t(L, K0, V0, R), K, V) :- ( K == K0 -> V = V0 ; K @< K0 -> got(L, K, V) ; got(R, K, V) ).
all_put([], T, T).
all_put([K-V|KVs], T0, T) :- put(T0, K, V, T1), all_put(KVs, T1, T).
in_order(nil, L, L).
in_order(t(L, K, V, R), Kvs, Rest) :- in_order(L, Kvs, [K-V|Kvs1]), in_order(R, Kvs1, Rest).
law(( all_put([m-1, c-2, x-3, c-4, "s"-5, 7-_X, z-_Y], nil, T), in_order(T, L, []),
     findall(K-V, ( member(K, [c, 7, q, "s"]), got(T, K, V) ), G) ), L-G,
    [[7-_, "s"-5, c-4, m-1, x-3, z-_]-[c-4, 7-_, "s"-5]]).
mirrored(nil, nil).
mirrored(t(L, K, V, R), t(R1, K, V, L1)) :- mirrored(L, L1), mirrored(R, R1).
height(nil, 0).
height(t(L, _, _, R), H) :- height(L, A), height(R, B), H is max(A, B)+1.
law(( numlist(1, 7, Ns), findall(N-N, member(N, Ns), KVs), all_put(KVs, nil, T), height(T, H),
     mirrored(T, M), in_order(M, L, []) ), H-L, [7-[7-7, 6-6, 5-5, 4-4, 3-3, 2-2, 1-1]]).
derived(x, 1).
derived(N, 0) :- number(N).
derived(A+B, C+D) :- derived(A, C), derived(B, D).
derived(A*B, A*D+B*C) :- derived(A, C), derived(B, D).
simple(A+B, S) :- !,
    simple(A, C), simple(B, D),
    ( C == 0 -> S = D ; D == 0 -> S = C ; number(C), number(D) -> S is C+D ; S = C+D ).
simple(A*B, S) :- !,
    simple(A, C), simple(B, D),
    ( ( C == 0 ; D == 0 ) -> S = 0 ; C == 1 -> S = D ; D == 1 -> S = C ; S = C*D ).
simple(A, A).
law(( derived(x*x+3*x+1, D), simple(D, S) ), D/S, [(x*1+x*1+(3*1+x*0)+0)/(x+x+3)]).
valued(X, Env, V) :- atom(X), !, memberchk(X=V, Env).
valued(N, _, N) :- number(N), !.
valued(let(X, A, B), Env, V) :- valued(A, Env, W), valued(B, [X=W|Env], V).
valued(A+B, Env, V) :- valued(A, Env, X), valued(B, Env, Y), V is X+Y.
valued(A*B, Env, V) :- valued(A, Env, X), valued(B, Env, Y), V is X*Y.
law(( member(E, [let(x, 3, x*x+y), let(x, 2, let(x, x+1, x)), z, 1+a]),
     all(V, valued(E, [y=10], V), Vs) ), E-Vs,
    [let(x, 3, x*x+y)-[19], let(x, 2, let(x, x+1, x))-[3], z-[], 1+a-[]]).
digits([C|Cs], N0, N, Rest) :- C >= 0'0, C =< 0'9, !, N1 is N0*10+C-0'0, digits(Cs, N1, N, Rest).
digits(Cs, N, N, Cs).
law(( member(A, ['123+4', x, '18446744073709551616', '']), atom_codes(A, Cs), digits(Cs, 0, N, R),
     atom_codes(B, R) ), N-B, [123-'+4', 0-x, 18446744073709551616-'', 0-'']).

% An output that has a value already, or part of one
law(( member(F, [55, 55.0, 56, foo, f(_), "55"]), ( fib_cut(10, F) -> R = yes ; R = no ) ), R,
    [yes, no, no, no, no, no]).
law(( member(P, [fib_first, fib_guard, fib_if, fib_last]),
     findall(F, ( member(F, [13, 14]), call(P, 7, F) ), Fs) ), P-Fs,
    [fib_first-[13], fib_guard-[13], fib_if-[13], fib_last-[13]]).
law(( member(S-H, [16-52, 16-_, _-52, 16-53, 15-_]), all(S-H, collatz(7, S, H), L) ), L,
    [[16-52], [16-52], [16-52], [], []]).
law(( member(R, [[c|_], [_, _, _], [_, _], [X, Y, X], [_|x]]), all(R-X-Y, turned([a, b, c], R), L) ), L,
    [[[c, b, a]-_-_], [[c, b, a]-_-_], [], [], []]).
law(( member(A-B, [[1|_]-_, _-[5|_], [2|_]-_, [_, _]-_, _-[]]),
     all(A-B, parted([3, 1, 4, 1, 5], 3, A, B), L) ), L,
    [[[1, 1]-[3, 4, 5]], [], [], [[3, 1]-[4, 1, 5]], []]).
% Nothing runs where the head does not fit
endless :- endless.
only_b(_, b) :- endless.
only_b(1, c).
law(( all(X, only_b(1, a), A), all(X, ( X = c, only_b(1, X) ), B) ), A-B, [[]-[c]]).
wrapped(X, f(Y)) :- note(ran), Y = X.
law(( member(Y, [f(_), f(1), f(2), g(_), _]), noted(wrapped(1, Y), L) ), L-Y,
    [[ran]-f(1), [ran]-f(1), [ran, no]-f(2), [no]-g(_), [ran]-f(1)]).
late(X, Y) :- note(ran), Y = X.
law(( member(Y, [1, 2, _]), noted(late(1, Y), L) ), L-Y, [[ran]-1, [ran, no]-2, [ran]-1]).
% The cut has chosen before the output is compared
chosen(X, Y) :- X > 0, !, Y = plus.
chosen(_, minus).
chosen_early(X, plus) :- X > 0, !.
chosen_early(_, minus).
law(( member(Y, [plus, minus, _]), all(Y, chosen(1, Y), A), all(Y, chosen_early(1, Y), B) ), A-B,
    [[plus]-[plus], []-[minus], [plus]-[plus]]).

% One variable for both outputs, or for an output and a part of an input
twice(X, Y, Y) :- X = Y.
two(X, X, Y) :- Y is X+1.
two_swapped(X, Y, X) :- Y is X+1.
law(( all(A, two(1, A, A), L1), all(A, two_swapped(1, A, A), L2), all(A, twice(1, A, A), L3),
     all(A, parted([1, 2], 1, A, A), L4), all(A, parted([], 1, A, A), L5), all(A, collatz(1, A, A), L6),
     all(A, halves([x, X], A, A), L7) ), [L1, L2, L3, L4, L5, L6, L7]-X,
    [[[], [], [1], [], [[]], [], [[x]]]-_]).
part(f(X), X).
swap(f(X, Y), f(Y, X)).
law(( all(Z, part(f(Z), Z), A), all(Z, swap(f(Z, 1), Z), B0),
     ( B0 = [Z1], Z1 = f(1, Z2), Z1 == Z2 -> B = cyclic ; B = other ),
     all(X-Y, swap(f(X, Y), f(1, X)), C), all(X-Y, swap(f(X, Y), f(1, 2)), D) ), [A, B, C, D],
    [[[_], cyclic, [_-1], [2-1]]]).
law(( all(L, joined([1], [2], [1|L]), A), all(L, joined([1, L], [2], [_, 3|_]), B),
     all(L, joined([L], [2], L), C0), length(C0, C), all(N, counted([N, N], N), D) ), [A, B, C, D],
    [[[[2]], [3], 1, [2]]]).
filled(X, X, _).
filled(_, Y, Y) :- Y = z.
law(( all(A, filled(A, A, A), L1), all(A-B, filled(A, B, A), L2), all(A-B, filled(A, A, B), L3),
     all(A, filled(q, A, A), L4) ), [L1, L2, L3, L4], [[[_, z], [A-A, z-z], [_-_, z-z], [q, z]]]).

% A second answer, a third one, and answers that a later condition refuses
some(1, a).
some(1, b).
some(2, c).
some(N, d) :- N > 1.
some(N, e) :- N > 5, N < 7.
law(( member(N, [1, 2, 3, 6, 0]), all(X, some(N, X), Xs) ), N-Xs,
    [1-[a, b], 2-[c, d], 3-[d], 6-[d, e], 0-[]]).
law(( some(1, X), X \== a ), X, [b]).
law(( some(N, X), N == 2 ), X, raises(instantiation_error)).
root(X, Y) :- Y is sqrt(X).
root(X, Y) :- X > 0, Y is -sqrt(X).
law(( member(X, [4, 0, 2.25]), all(Y, root(X, Y), Ys) ), Ys, [[2.0, -2.0], [0.0], [1.5, -1.5]]).
law(( root(4, Y), Y < 0 ), Y, [-2.0]).
between_(L, H, L) :- L =< H.
between_(L, H, X) :- L < H, M is L+1, between_(M, H, X).
law(( all(X, between_(1, 5, X), A), all(X, ( between_(1, 5, X), X mod 2 =:= 0 ), B),
     all(X, between_(3, 3, X), C), all(X, between_(4, 3, X), D) ), [A, B, C, D],
    [[[1, 2, 3, 4, 5], [2, 4], [3], []]]).
law(( all(X-Y, ( between_(1, 3, X), between_(X, 3, Y), X+Y =:= 4 ), L), findall(X1,
     ( between_(1, 40, X1), between_(1, 40, Y1), X1*Y1 =:= 36 ), Xs), length(Xs, N) ), L-N,
    [[1-3, 2-2]-9]).
natural(0).
natural(N) :- natural(M), N is M+1.
law(( up_to(4, natural(N)) ), N, [0, 1, 2, 3]).
law(( natural(N), N*N > 50, ! ), N, [8]).
way(a, b).
way(b, c).
way(b, d).
way(c, e).
way(d, e).
reached(X, X).
reached(X, Z) :- way(X, Y), reached(Y, Z).
law(( all(Y, reached(b, Y), A), all(X, reached(X, d), B), all(x, reached(a, e), C) ), [A, B, C],
    [[[b, c, e, d, e], [d, a, b], [x, x]]]).

% Errors that only come when the search goes back into a later clause
sign_or_name(foo, a).
sign_or_name(N, b) :- N > 0.
law(( member(X, [foo, 1, -1, bar]), all(Y, sign_or_name(X, Y), L) ), L,
    [[a, error(type_error(evaluable, foo/0))], [b], [], [error(type_error(evaluable, bar/0))]]).
law(( sign_or_name(foo, Y), ! ), Y, [a]).
law(( sign_or_name(foo, Y), Y == b ), Y, raises(type_error(evaluable, foo/0))).
law(( ( sign_or_name(foo, Y) -> true ; Y = none ) ), Y, [a]).
law(( \+ sign_or_name(foo, _) -> R = no ; R = yes ), R, [yes]).
law(( \+ sign_or_name(bar, _) ), x, raises(type_error(evaluable, bar/0))).
deep_error(0, done).
deep_error(N, X) :- N =\= 0, M is N-1, deep_error(M, X).
deep_error(N, X) :- N =:= 3, X is foo+1.
law(( all(X, deep_error(2, X), A), all(X, deep_error(5, X), B),
     ( deep_error(5, C) -> true ) ), [A, B, C],
    [[[done], [done, error(type_error(evaluable, foo/0))], done]]).
checked(X, ok) :- X \== bad.
checked(X, _) :- X == bad, throw(refused(X)).
checked(_, last).
law(( member(X, [good, bad]), findall(Y, catch(checked(X, Y), refused(Z), Y = refused(Z)), L) ), L,
    [[ok, last], [refused(bad)]]).
law(( member(X, [1, 0]), all(Y, ( inverse(X, Y) ; Y = after ), L) ), L,
    [[1, after], [error(evaluation_error(zero_divisor))]]).

% A part without a value is passed on as it is, and a test that looks at it says what it says now
kind(X, unbound) :- var(X), !.
kind(X, integer) :- integer(X), !.
kind(X, rational) :- rational(X), !.
kind(X, float) :- float(X), !.
kind(X, string) :- string(X), !.
kind([], empty) :- !.
kind(X, atom) :- atom(X), !.
kind([_|_], list) :- !.
kind(_, compound).
kinds([], []).
kinds([X|Xs], [K|Ks]) :- kind(X, K), kinds(Xs, Ks).
law(( kinds([_, 1, 18446744073709551616, 1r2, 2r2, 1.0, "a", a, [], '[]', [_], f(_), f(), "", ''],
     Ks) ), Ks,
    [[unbound, integer, integer, rational, integer, float, string, atom, empty, atom, list, compound,
     compound, string, atom]]).
letter(a).
letter(b).
letter(c, 1).
letter(d, 2).
law(( all(X, letter(X), A), all(X, letter(X, 2), B),
     all(f(X), ( Y = f(X), arg(1, Y, Z), letter(Z) ), C) ), [A, B, C], [[[a, b], [d], [f(a), f(b)]]]).
is_a(X, yes) :- X == a, !.
is_a(_, no).
is_f(f(a), yes) :- !.
is_f(_, no).
law(( all(X-R, is_a(X, R), A), all(X-R, is_f(X, R), B), all(X-R, is_f(f(X), R), C),
     all(X-R, is_f(f(X, X), R), D) ), [A, B, C, D], [[[_-no], [f(a)-yes], [a-yes], [_-no]]]).
apart(X, Y, R) :- ( X \== Y -> R = different ; R = same ).
no_match(X, Y, R) :- ( X \= Y -> R = apart ; R = may_match ).
law(( member(X-Y, [_-_, Z-Z, f(Z)-f(Z), f(Z)-f(_), f(Z)-f(1), a-_, g(_)-f(_)]), apart(X, Y, A),
     no_match(X, Y, B) ), A-B,
    [different-may_match, same-may_match, same-may_match, different-may_match, different-may_match,
     different-may_match, different-apart]).
given(f(X), Y) :- X = a, Y = 1.
given(f(X), Y) :- X = b, Y = 2.
law(( all(X-Y, given(f(X), Y), A), all(Y, given(f(b), Y), B), all(X, given(f(X), 2), C) ), [A, B, C],
    [[[a-1, b-2], [2], [b]]]).
renamed(f(X, Y), g(Y, X, Z, Z)).
law(( renamed(f(A, B), T), T = g(B1, A1, C, D), A == A1, B == B1, C == D, A \== C ), T,
    [g(_, _, A, A)]).
law(( T = f(_, [_|_]), renamed(T, U), arg(1, U, L), arg(2, U, X), arg(1, T, Y), X == Y, L = [Y|_],
     T = f(a, [_|b]) ), T-U, [f(a, [a|b])-g([a|b], a, A, A)]).
boxed(X, [X, Y, f(Y)]).
law(( boxed(A, L1), boxed(A, L2), L1 = [_, B|_], L2 = [_, C|_], B \== C, L1 = L2, B == C ), L1,
    [[_, A, f(A)]]).
largest([X], X) :- !.
largest([X|Xs], M) :- largest(Xs, N), ( X @> N -> M = X ; M = N ).
law(( member(L, [[_, 1, a], [1, _], [f(_), f(1)], [_, _]]), largest(L, M),
     ( var(M) -> R = variable ; R = M ) ), R, [a, 1, f(1), variable]).
filled_in([], _).
filled_in([X|Xs], N) :- ( var(X) -> X = N ; true ), M is N+1, filled_in(Xs, M).
law(( L = [_, b, _, X, X], filled_in(L, 1) ), L, [[1, b, 3, 4, 4]]).
law(( member(T, [_, f(_), f(a), a, [_]]), all(T-N, ( T = f(X), atom(X), N = X ), L) ), L,
    [[], [], [f(a)-a], [], []]).
summed_up(T, N) :-
    (   var(T) -> N = 0
    ;   number(T) -> N = T
    ;   T = [X|Y] -> summed_up(X, A), summed_up(Y, B), N is A+B
    ;   N = 0
    ).
law(( summed_up([1, _, [2, a|_], 3.5], N) ), N, [6.5]).

% Parts that are shared stay shared, and a term that contains itself is an input like any other
grown(0, X, X) :- !.
grown(N, X, Y) :- M is N-1, grown(M, f(X, X), Y).
depth(X, D) :- ( compound(X) -> arg(1, X, Y), depth(Y, E), D is E+1 ; D = 0 ).
law(( grown(200, a, T), depth(T, D), arg(1, T, A), arg(2, T, B), same_term(A, B) ), D, [200]).
law(( grown(60, X, T), depth(T, D), term_variables(T, Vs), X = 1 ), D-Vs, [60-[1]]).
law(( L = [a, b|L], nth(7, L, X), Y = f(Y, 1), part_of(Y, Z), Z == Y ), X, [a]).
part_of(f(X, _), X).
law(( X = [1, 2|X], first_three(X, L) ), L, [[1, 2, 1]]).
first_three([A, B, C|_], [A, B, C]).
law(( X = f(X), boxed(X, [Y|_]), X == Y, renamed(f(X, 1), g(A, B, C, C)), B == X ), A, [1]).

% In a condition, below \+ and in once/1 the first answer counts
among(X, [X|_]).
among(X, [_|Xs]) :- among(X, Xs).
found(X, L, R) :- ( among(X, L) -> R = yes ; R = no ).
law(( member(X-L, [b-[a, b, c], d-[a, b, c], b-[b, b], 1-[1.0, 1], f(a)-[f(b), f(a)], x-[], b-[a|b]]),
     found(X, L, R) ), R, [yes, no, yes, yes, yes, no, no]).
law(( among(a, [Y, b]) -> true ; Y = none ), Y, [a]).
law(( found(X, [f(1), g(2), g(3)], R), once(among(g(Y), [f(1), g(2), g(3)])) ), X-Y-R, [f(1)-2-yes]).
law(( all(X, among(X, [1, 2, 1]), A), all(x, among(1, [1, 2, 1]), B),
     all(X, ( among(X, [1, 2, 3]), X > 1 ), C) ), [A, B, C], [[[1, 2, 1], [x, x], [2, 3]]]).
not_among(X, L) :- \+ among(X, L).
law(( member(X-L, [b-[a, b], c-[a, b], _-[a], c-[a, _]]), ( not_among(X, L) -> R = X ; R = no ) ), R,
    [no, c, no, no]).
% Bindings of the condition stay, those below \+ do not
first_big(L, X, R) :- ( among(X, L), X > 10 -> R = big ; X = none, R = small ).
law(( first_big([3, 12, 40], X, A), first_big([1, 2], Y, B), first_big([], Z, C) ), [X-A, Y-B, Z-C],
    [[12-big, none-small, none-small]]).
law(( \+ \+ among(X, [1, 2]), var(X) -> R = var ; R = bound ), R, [var]).
looked_up(K, L, V) :- once(among(K-V, L)).
law(( member(K, [b, c, _]), all(K-V, looked_up(K, [a-1, b-2, b-3], V), L) ), L, [[b-2], [], [a-1]]).
% Something is left to do after the head and fails, then the next clause is tried
step(1, X) :- X = a, 1 =:= 2.
step(1, X) :- X = b.
step(1, X) :- X = c.
step(N, X) :- N > 1, M is N-1, step(M, X), X == c.
law(( ( step(1, X) -> true ), \+ ( step(1, Y), Y == a ), once(( step(1, Z), Z @> b )),
     once(step(3, U)) ), [X, Z, U], [[b, c, c]]).
law(( all(X, ( step(1, X) -> true ), A), all(X, step(2, X), B),
     ( \+ step(0, _) -> C = none ; C = some ) ), [A, B, C], [[[b], [c], none]]).
% What an earlier clause noted is noted once, and later clauses are not tried after an answer
tried(1, X) :- note(first), X = 1.
tried(1, X) :- note(second), X = 2.
tried(1, _) :- throw(too_far).
law(( noted(( tried(1, X) -> true ), A), noted(once(( tried(1, Y), Y > 1 )), B),
     noted(\+ tried(1, _), C) ), [X-A, Y-B, C], [[1-[first], 2-[first, second], [first, no]]]).
law(( catch(( tried(1, X), X > 2 ), E, true) ), E, [too_far]).
% Conditions within conditions, soft cuts, and cuts that reach only as far as they should
graded(N, G) :- ( N > 89 -> G = a ; N > 79 -> G = b ; ( N < 0 ; N > 100 ) -> G = none ; G = c ).
law(( member(N, [95, 85, 10, -1, 101]), graded(N, G) ), G, [a, b, c, none, a]).
nested(X, Y, R) :-
    ( ( X > 0 -> Y > 0 ; Y < 0 ) -> R = same ; \+ ( X =\= 0, Y =\= 0 ) -> R = zero ; R = other ).
law(( member(X-Y, [1-1, 1-(-1), -1-(-2), 0-5, 0-0]), nested(X, Y, R) ), R,
    [same, other, same, zero, zero]).
soft(X, L, R) :- ( among(X, L), X > 1 *-> R = found ; X = 0, R = none ).
law(( all(X, soft(X, [1, 2, 3], _), A), all(X-R, soft(X, [1], R), B) ), A-B, [[2, 3]-[0-none]]).
local_cut(X, R) :- ( X = 1, ! ; X = 2 ), R = in.
local_cut(_, out).
condition_cut(X, R) :- ( ( X > 1, ! ; X =:= 0 ) -> R = in ; R = no ).
condition_cut(_, out).
not_cut(X, R) :- \+ ( X > 1, !, fail ), R = in.
not_cut(_, out).
law(( member(X, [0, 1, 2, 3]), all(R, local_cut(X, R), A), all(R, condition_cut(X, R), B),
     all(R, not_cut(X, R), C) ), X-[A, B, C],
    [0-[[out], [in, out], [in, out]], 1-[[in], [no, out], [in, out]],
     2-[[in, out], [in, out], [in, out]], 3-[[out], [in, out], [in, out]]]).
branch_cut(X, R) :- ( X > 1 -> !, R = in ; R = low ).
branch_cut(_, out).
law(( member(X, [1, 2]), all(R, branch_cut(X, R), L) ), L, [[low, out], [in]]).
no_else(X, R) :- ( X > 1 -> R = big ).
no_else(_, any).
law(( member(X, [1, 2]), all(R, no_else(X, R), L) ), L, [[any], [big, any]]).
some_way(X, R) :- ( X = 1 ; X = 2 ), R = X.
law(( all(R, some_way(_, R), A), all(R, some_way(2, R), B), once(some_way(X, _)) ), [A, B, X],
    [[[1, 2], [2], 1]]).
all_small([]).
all_small([X|Xs]) :- X < 10, all_small(Xs).
law(( member(L, [[1, 2], [1, 20, a], [1, a, 20], []]), all(x, ( all_small(L) -> true ), R) ), R,
    [[x], [], [error(type_error(evaluable, a/0))], [x]]).
law(( forall(among(X, [1, 2, 3]), X < 4), \+ forall(among(X, [1, 2, 3]), X < 3) ), X, [_]).

% Goals that wait for an output run at the moment when it gets its value
woken_first(0, Y) :- Y = 1, note(body).
woken_first(1, 1) :- note(body).
woken_first(2, Y) :- note(body), Y = 1.
law(( member(N, [0, 1, 2]), noted(( freeze(Y, note(woken(Y))), woken_first(N, Y) ), L) ), L,
    [[woken(1), body], [woken(1), body], [body, woken(1)]]).
law(( noted(( freeze(F, note(f(F))), fib_cut(7, F) ), A),
     noted(( freeze(F1, note(f(F1))), fib_first(7, F1) ), B),
     noted(( when(nonvar(R), note(R)), turned([1, 2], R) ), C) ), [A, B, C],
    [[[f(13)], [f(13)], [[2, 1]]]]).
law(( noted(( freeze(A, note(a(A))), freeze(B, note(b(B))), parted([1, 5, 2], 2, A, B) ), L1),
     noted(( freeze(S, note(s(S))), freeze(H, note(h(H))), collatz(5, S, H) ), L2) ), L1-L2,
    [[a([1|_]), b([5|_])]-[s(5), h(16)]]).
% A waiting goal that fails sends the search to the next clause, or back
law(( all(X, ( dif(X, a), some(1, X) ), A), all(X, ( freeze(X, X @> c), some(6, X) ), B),
     all(X, ( dif(X, 55), fib_cut(10, X) ), C),
     all(X, ( dif(X, 55), fib_guard(10, X) ), D) ), [A, B, C, D], [[[b], [d, e], [], []]]).
law(( all(X, ( dif(X, d), some(X, 1) ), A), all(X, ( dif(X, minus), chosen_early(-1, X) ), B),
     all(X, ( dif(X, plus), chosen_early(1, X) ), C),
     all(X, ( dif(X, plus), chosen(1, X) ), D) ), [A, B, C, D], [[[], [], [minus], []]]).
law(( ( freeze(X, X > 1), some_way(X, _) -> true ), \+ ( freeze(Y, fail), collatz(5, Y, _) ),
     ( freeze(Z, Z > 2), some_way(Z, _) -> R = yes ; R = no ) ), X-R, [2-no]).
law(catch(( freeze(X, throw(seen(X))), fib_cut(9, X) ), Ball, true), Ball, [seen(34)]).
law(( all(L, ( dif(L, [1, 2, 3]), joined([1], [2, 3], L) ), A),
     all(L, ( dif(L, [1, 2, X]), joined([1], [2, 3], L) ), B0), length(B0, B), var(X) ), A-B, [[]-1]).
% It may call the same predicate, or change what the caller sees
law(( noted(( freeze(F, ( fib_cut(F, G), note(G) )), fib_cut(5, F) ), A),
     noted(( freeze(R, ( turned(R, L), note(L) )), turned([1, 2, 3], R) ), B) ), [A, B, F, G, R, L],
    [[[5], [[1, 2, 3]], 5, 5, [3, 2, 1], [1, 2, 3]]]).
law(( freeze(X, Y = 2), pair_up(1, X, Y, R) ), X-Y-R, [2-2-2]).
pair_up(X0, X, Y, R) :- X is X0+1, ( var(Y) -> R = unbound ; R = Y ).
law(( freeze(X, Y = 2), all(X-Y, two_known(1, X, Y), L) ), L, [[2-2]]).
two_known(X0, X, Y) :- X is X0+1, Y is X0+2.
two_known(X0, X, Y) :- X is X0+1, Y is X0+1.
% The value of the attribute decides, also for a variable that is passed on
only:attr_unify_hook(Low-High, X) :-
    ( integer(X) -> X >= Low, X =< High ; var(X), put_attr(X, only, Low-High) ).
within(X, Low, High) :- put_attr(X, only, Low-High).
law(( all(X, ( within(X, 2, 3), some_way(X, _) ), A), all(X, ( within(X, 1, 9), fib_cut(6, X) ), B),
     all(X, ( within(X, 1, 7), fib_cut(6, X) ), C),
     all(X, ( within(X, 1, 7), summed([3, 4], X) ), D) ), [A, B, C, D], [[[2], [8], [], [7]]]).
law(( within(X, 1, 3), joined([X], [Y], L), L = [A, B], A == X, B == Y, \+ A = 4, A = 2 ), L, [[2, _]]).
law(( freeze(X, note(x(X))),
     noted(( turned([1, X, 3], L), L = [_, Z, _], note(turned), Z = 2 ), N) ), L-N,
    [[3, 2, 1]-[turned, x(2)]]).
law(( freeze(X, note(x(X))), noted(( final([1, X], Z), note(found), Z = 5 ), A),
     noted(( among(X, [7, 8]) -> note(end) ; true ), B) ), X-A-B, [5-[found, x(5)]-[]]).
law(( dif(X, Y), apart(X, Y, A), no_match(X, Y, B), same_two(X, Y, C), renamed(f(X, Y), g(P, Q, _, _)),
     \+ P = Q ), [A, B, C], [[different, apart, no]]).
law(( when(ground(A+B), S = done), parted([1, 9], 5, A, B) ), [A, B, S], [[[1], [9], done]]).
law(( when(?=(A, B), S = decided), parted([1, 9], 5, A, B) ), [A, B, S], [[[1], [9], decided]]).
law(( freeze(X, true), copied(X, Y), frozen(Y, freeze(Z, G)), Z == X ), G, [user:true]).
copied(X, Y) :- Y = X.

% What an error says, and what it leaves behind
context_of(Goal, Error-PI) :-
    catch(( Goal, fail ), error(Error, C), ( nonvar(C), C = context(PI, _) -> true ; PI = none )).
law(( member(X, [foo, _, f(x), "ab", [], [1, 2]]), all(F, fact(X, F), E) ), E,
    [[error(type_error(evaluable, foo/0))], [1], [error(type_error(evaluable, x/0))],
     [error(type_error(character, "ab"))], [error(type_error(evaluable, []))],
     [error(type_error(character, [1, 2]))]]).
law(( member(L, [[1, a], [1, _], [1|b], [1, "ab"]]), all(S, summed(L, S), R) ), R,
    [[error(type_error(evaluable, a/0))], [error(instantiation_error)], [],
     [error(type_error(character, "ab"))]]).
law(( context_of(inverse(0, _), A), context_of(divided(1, 0, _), B), context_of(shifted(1.0, 2, _), C),
     context_of(shifted(1, a, _), D), context_of(compared(a, 1, _), E),
     context_of(half(_, _), F) ), [A, B, C, D, E, F],
    [[evaluation_error(zero_divisor)-(/)/2, evaluation_error(zero_divisor)-(//)/2,
     type_error(integer, 1.0)-(<<)/2, type_error(evaluable, a/0)-(system:(is)/2),
     type_error(evaluable, a/0)-(system:(<)/2), instantiation_error-(system:(is)/2)]]).
law(( context_of(parted([1, a, 2], 1, _, _), A), context_of(fib_cut(a, _), B),
     context_of(nth(x, [a, b], _), C), context_of(sign_of(z, _), D) ), [A, B, C, D],
    [[type_error(evaluable, a/0)-(system:(=<)/2), type_error(evaluable, a/0)-(system:(<)/2),
     type_error(evaluable, x/0)-(system:(>)/2), type_error(evaluable, z/0)-(system:(>)/2)]]).
law(( context_of(root(-1, _), A), context_of(root(a, _), B), context_of(raised(1000, _), C),
     context_of(product_mod(1, 2, 0, _), D) ), [A, B, C, D],
    [[evaluation_error(undefined)-(system:(is)/2), type_error(evaluable, a/0)-(system:(is)/2),
     evaluation_error(float_overflow)-(system:(is)/2), evaluation_error(zero_divisor)-(mod)/2]]).
called_wrong(X, Y) :- X > 0, Y0 = X, call(Y0), Y = 1.
law(all(Y, called_wrong(1, Y), L), L, [[error(type_error(callable, 1))]]).
law(( catch(parted([1, a], 1, L, G), error(_, _), true), var(L), var(G) -> R = free ; R = bound ), R,
    [free]).
law(( L = [X, Y, a], catch(numbered(L, 1), error(type_error(T, C), _), true) ), [T, C, X, Y],
    [[evaluable, a/0, _, _]]).
numbered([], _).
numbered([X|Xs], N) :- ( var(X) -> X = N ; X > 0 ), M is N+1, numbered(Xs, M).
% Balls come through any number of calls, and only their copy
fallen(0, X) :- throw(fallen(X, _)).
fallen(N, X) :- N > 0, M is N-1, fallen(M, f(X)), note(back).
law(( noted(catch(fallen(5, X), fallen(Y, Z), true), L), var(X), var(Z) ), Y-L, [f(f(f(f(f(_)))))-[]]).
guarded(N, R) :- catch(fallen_if(N, R0), odd(M), R0 = odd(M)), R = R0.
fallen_if(N, R) :- ( N mod 2 =:= 1 -> throw(odd(N)) ; R = even ).
law(( member(N, [1, 2]), guarded(N, R) ), R, [odd(1), even]).
law(( member(N, [1, 2]), all(R, ( catch(fallen_if(N, R), E, true), note(E) ), L) ), L, [[_], [even]]).
rethrown(N, X) :- catch(rethrown_(N, X), error(E, _), throw(at(N, E))).
rethrown_(N, X) :- ( N > 0 -> M is N-1, rethrown(M, X) ; X is N+a ).
law(catch(rethrown(3, _), B, true), B, [at(0, type_error(evaluable, a/0))]).
% The first error counts, and it is that of the first clause that has one
first_error(X, _) :- X < 1, fail.
first_error(_, Y) :- Y is b+1.
first_error(_, c).
law(( all(Y, first_error(1, Y), A), all(Y, first_error(a, Y), B) ), A-B,
    [[error(type_error(evaluable, b/0))]-[error(type_error(evaluable, a/0))]]).
two_errors(X, Y, Z) :- Z is X+Y.
law(( member(X-Y, [a-b, _-b, a-_, 1-b, (a+1)-(b+1)]), context_of(two_errors(X, Y, _), E) ), E,
    [type_error(evaluable, b/0)-(system:(is)/2), type_error(evaluable, b/0)-(system:(is)/2),
     instantiation_error-(system:(is)/2), type_error(evaluable, b/0)-(system:(is)/2),
     type_error(evaluable, b/0)-(system:(is)/2)]).
cleaned(N, X) :- setup_call_cleanup(note(open(N)), inner(N, X), note(close(N))).
inner(0, 0) :- !.
inner(N, X) :- M is N-1, cleaned(M, Y), X is Y+1.
law(( noted(cleaned(2, X), L) ), X-L, [2-[open(2), open(1), open(0), close(0), close(1), close(2)]]).

% The program is changed between two calls, and while a call runs
:- dynamic([price/2, rate/1, level/2]).
price(tea, 3).
price(cake, 5).
rate(2).
cost(Item, Cost) :- price(Item, P), rate(R), Cost is P*R.
costs([], 0).
costs([I|Is], C) :- cost(I, C1), costs(Is, C2), C is C1+C2.
law(( costs([tea, cake], A), retract(rate(2)), all(C, costs([tea], C), B), assertz(rate(3)),
     costs([tea, cake], C1), assertz(price(tea, 4)), all(C, costs([tea], C), D), retract(price(tea, 4)),
     retract(rate(3)), assertz(rate(2)), costs([tea, cake], E) ), [A, B, C1, D, E],
    [[16, [], 24, [9, 12], 16]]).
level(0, X) :- X = bottom.
level(N, X) :- N > 0, M is N-1, level(M, X).
law(( level(3, A), asserta((level(2, X) :- !, X = stopped)), level(3, B), level(1, C),
     once(retract((level(2, _) :- _))), level(3, D) ), [A, B, C, D],
    [[bottom, stopped, bottom, bottom]]).
law(( once(retract((level(0, X0) :- B0))), all(X, level(2, X), A), assertz((level(0, X) :- X = floor)),
     all(X, level(2, X), B), once(retract((level(0, Y) :- Y = floor))), asserta((level(0, X0) :- B0)),
     all(X, level(2, X), C) ), [A, B, C], [[[], [floor], [bottom]]]).
% A call sees the clauses that were there when it began, the calls after the change see the new ones
:- dynamic([down/2, seen/1, twin/2]).
down(0, end).
down(N, X) :- N > 0, M is N-1, ( N =:= 2 -> asserta((down(1, short) :- !)) ; true ), down(M, X).
law(( all(X, down(4, X), A), all(X, down(1, X), B), retract((down(1, short) :- !)),
     all(X, down(1, X), C) ), [A, B, C], [[[short], [short], [end]]]).
twin(X, a) :- X > 0.
twin(X, b) :- X > 0.
law(( all(Y, ( twin(1, Y), ( Y == a -> assertz(twin(_, c)) ; true ) ), A), all(Y, twin(1, Y), B),
     retract(twin(_, c)), all(Y, ( twin(1, Y), ( Y == a -> retract((twin(X, b) :- X > 0)) ; true ) ),
     C), all(Y, twin(1, Y), D), assertz((twin(X, b) :- X > 0)) ), [A, B, C, D],
    [[[a, b], [a, b, c], [a, b], [a]]]).
counting(0) :- !.
counting(N) :- assertz(seen(N)), M is N-1, counting(M).
law(( counting(3), findall(N, retract(seen(N)), L) ), L, [[3, 2, 1]]).
tallied([], N, N).
tallied([X|Xs], N0, N) :- ( seen(X) -> N1 = N0 ; assertz(seen(X)), N1 is N0+1 ), tallied(Xs, N1, N).
law(( tallied([a, b, a, c, b], 0, N), tallied([a, d], 0, M), retractall(seen(_)), tallied([a, d], 0, K),
     retractall(seen(_)) ), [N, M, K], [[3, 1, 2]]).
% A definition that takes the place of another
:- dynamic(shape/2).
law(( abolish_all(shape/2), assertz((shape(X, Y) :- Y is X*X)), shape(5, A), retractall(shape(_, _)),
     assertz((shape(X, Y) :- Y is X+X)), shape(5, B), retractall(shape(_, _)),
     all(Z, shape(5, Z), C) ), [A, B, C], [[25, 10, []]]).
abolish_all(N/A) :- functor(H, N, A), retractall(H).
load(Name, Text) :-
    setup_call_cleanup(open_string(Text, S), load_files(Name, [stream(S), silent(true)]), close(S)).
law(( load(areas, ":- module(areas, [area/2]).\narea(sq(X), A) :- A is X*X.\n"), areas:area(sq(3), A),
     all(X, areas:area(re(2, 3), X), B), load(areas,
     ":- module(areas, [area/2]).\narea(sq(X), A) :- A is 10*X*X.\narea(re(X, Y), A) :- A is X*Y.\n"),
     areas:area(sq(3), C), areas:area(re(2, 3), D), load(areas,
     ":- module(areas, [area/2]).\narea(sq(_), A) :- user:note(A), A = seen.\n"),
     noted(areas:area(sq(3), E), L),
     all(X, areas:area(re(2, 3), X), F) ), [A, B, C, D, E, L-[unbound], F],
    [[9, [], 90, 6, seen, [_]-[unbound], []]]).
steps(N, Text) :-
    Climb = "climb(N, X) :- M is N-1, ( N =:= 3 -> user:changed ; true ), climb(M, X).\n",
    atomic_list_concat([":- module(stairs, [climb/2]).\nclimb(0, ", N, ") :- !.\n", Climb], Text).
:- dynamic(next_step/1).
changed :- ( retract(next_step(N)) -> steps(N, T), load(stairs, T) ; true ).
law(( steps(first, T), load(stairs, T), stairs:climb(5, A), assertz(next_step(second)),
     stairs:climb(5, B), stairs:climb(5, C), stairs:climb(1, D) ), [A, B, C, D],
    [[first, second, second, second]]).
% The value of a global variable, and what a string or a file receives, come from each call once
stored(0, _) :- !.
stored(N, K) :- nb_getval(K, X), Y is X+N, nb_setval(K, Y), M is N-1, stored(M, K).
law(( nb_setval(total, 0), stored(10, total), nb_getval(total, T) ), T, [55]).
backward(0, X, X) :- !.
backward(N, X0, X) :- b_setval(way, N), M is N-1, backward(M, [N|X0], X).
law(( b_setval(way, start), ( backward(3, [], X), b_getval(way, A),
     A > 1 ; b_getval(way, B) ) ), [X, A, B], [[_, _, start]]).
printed(0) :- !.
printed(N) :- write(N), M is N-1, printed(M), write(N).
law(with_output_to(string(S), printed(3)), S, ["321123"]).

% The same predicate with other arguments known: adding and taking apart, looking up and listing
added(z, Y, Y).
added(s(X), Y, s(Z)) :- added(X, Y, Z).
law(( added(s(s(z)), s(z), A), added(s(z), B, s(s(z))), all(C, added(C, s(z), s(s(z))), Cs),
     all(X-Y, added(X, Y, s(z)), Ds), all(X+Y+Z, up_to(3, added(X, Y, Z)), Es),
     all(Y+Z, added(s(z), Y, Z), Fs), all(x, added(s(z), z, z), G) ), [A, B, Cs, Ds, Es, Fs, G],
    [[s(s(s(z))), s(z), [s(z)], [z-s(z), s(z)-z], [z+A+A, s(z)+B+s(B), s(s(z))+C+s(s(C))], [D+s(D)],
     []]]).
law(( all(L, up_to(3, counted(L, _)), A), all(N, up_to(2, counted([a|_], N)), B),
     all(T, up_to(1, counted([a|T], 1)), C) ), [A, B, C], [[[[], [_], [_, _]], [1, 2], [[]]]]).
law(( all(X-Y-Z, up_to(3, zipped(X, Y, Z)), A), all(X, zipped(X, [1, 2], [_-_, a-_]), B) ), A-B,
    [[[]-[]-[], [A]-[B]-[A-B], [C, D]-[E, F]-[C-E, D-F]]-[[_, a]]]).
law(( all(L-R, up_to(3, turned(L, R)), A), all(L, up_to(1, turned(L, [1, 2])), B) ), A-B,
    [[[]-[], [A]-[A], [B, C]-[C, B]]-[[2, 1]]]).
law(( all(X, nth(1, X, a), A), all(N, nth(N, [a, b], a), B), all(N, nth(N, [a, b], b), C) ), [A, B, C],
    [[[[a|_]], [1], [error(instantiation_error)]]]).
law(( all(N-K, ( which(N, K), number(N) ), A), all(K, which([_], K), B),
     all(x, which(f, atom), C) ), [A, B, C],
    [[[1-integer, 1.0-float, 1r3-rational, -1-negative, 18446744073709551616-large,
     -9223372036854775808-least, 0.0-zero, -0.0-negative_zero], [list], []]]).
law(( all(E, derived(E, 1), A), all(E, up_to(3, derived(E, 1+0)), B) ), A-B, [[x]-[]]).
law(( mirrored(T, t(nil, a, 1, t(nil, b, 2, nil))), all(U, up_to(2, mirrored(U, U)), L) ), T-L,
    [t(t(nil, b, 2, nil), a, 1, nil)-[nil, t(nil, _, _, nil)]]).
law(( all(A-B, joined(A, B, [1, 2]), L1), all(A, joined(A, A, [1, 2, 1, 2]), L2),
     all(A, joined(A, A, [1, 2, 3]), L3),
     all(A, ( joined([1], A, A), A = [1|B], A == B ), [_]) ), [L1, L2, L3],
    [[[[]-[1, 2], [1]-[2], [1, 2]-[]], [[1, 2]], []]]).
law(( member(X/Y/Z, [1/2/_, 1/_/3, _/2/3, 1/2/3, 1/2/4, _/_/3]), all(X/Y/Z, sum_of(X, Y, Z), L) ), L,
    [[1/2/3], [1/2/3], [1/2/3], [1/2/3], [], [0/3/3, 1/2/3, 2/1/3, 3/0/3]]).
sum_of(X, Y, Z) :- integer(X), integer(Y), !, Z is X+Y.
sum_of(X, Y, Z) :- integer(X), integer(Z), !, Y is Z-X.
sum_of(X, Y, Z) :- integer(Y), integer(Z), !, X is Z-Y.
sum_of(X, Y, Z) :- integer(Z), between_(0, Z, X), Y is Z-X.

% Called by name, by other predicates that take a goal, and from other modules
law(( G = fib_cut(8), call(G, A), call(fib_cut, 8, B), H =.. [fib_cut, 8, C], call(H),
     maplist(fib_cut, [5, 6, 7], D), maplist(fib_cut(10), [E, F]) ), [A, B, C, D, E, F],
    [[21, 21, 21, [5, 8, 13], 55, 55]]).
law(( foldl(two_errors, [1, 2, 3], 0, S), foldl(put_all, [b, a], nil, T),
     partition(even, [1, 2, 3, 4], E, O), include(all_small, [[1], [10], []], I) ), [S, T, E, O, I],
    [[6, t(t(nil, a, a, nil), b, b, nil), [2, 4], [1, 3], [[1], []]]]).
put_all(K, T0, T) :- put(T0, K, K, T).
law(( findall(F, ( between_(1, 10, N), fib_cut(N, F) ), Fs), sum_list(Fs, S),
     findall(H, ( between_(1, 30, N), collatz(N, _, H) ), Hs), max_list(Hs, M),
     findall(P, ( between_(1, 20, P), prime(P) ), Ps) ), [S, M, Ps],
    [[143, 9232, [2, 5, 7, 11, 13, 17, 19]]]).
own:fib_cut(N, F) :- F is N*2.
own:both(N, A, B) :- fib_cut(N, A), user:fib_cut(N, B).
own:turned_twice(L, R) :- turned(L, L1), turned(L1, R).
law(( own:both(9, A, B), own:fib_cut(9, C), user:fib_cut(9, D), own:turned_twice([1, 2, 3], L),
     all(X, own:turned([1, 2], X), M) ), [A, B, C, D, L, M], [[34, 34, 18, 34, [1, 2, 3], [[2, 1]]]]).
law(( forall(member(M-K, [north-1, south-2]), ( assertz(M:share(K)),
     assertz(M:(scaled(X, Y) :- share(F), Y is X*F)) )), north:scaled(10, A), south:scaled(10, B),
     forall(member(M, [north, south]), ( M:retractall(share(_)), M:retractall(scaled(_, _)) )) ), A-B,
    [10-20]).

% Deep recursion, long loops, and long results
run_down(0) :- !.
run_down(N) :- M is N-1, run_down(M).
law(run_down(10000000), done, [done]).
climbed(0, 0).
climbed(N, X) :- N > 0, M is N-1, climbed(M, Y), X is Y+1.
law(climbed(1000000, X), X, [1000000]).
law(( numlist(1, 100000, L), counted(L, N), summed(L, 0, S), joined(L, [0], K), final(K, X),
     turned(L, [Y|_]) ), [N, S, X, Y], [[100000, 5000050000, 0, 100000]]).
law(( even(300000) -> R = yes ; R = no ), R, [yes]).
deep_term(0, nil) :- !.
deep_term(N, T) :- M is N-1, deep_term(M, U), T = s(U).
copied_deep(nil, nil).
copied_deep(s(X), s(Y)) :- copied_deep(X, Y).
law(( deep_term(200000, T), depth(T, D), copied_deep(T, U), T == U ), D, [200000]).
law(ackermann(2, 400, X), X, [803]).
open_end(T, T, 0) :- !.
open_end([x|L], T, N) :- M is N-1, open_end(L, T, M).
law(( open_end(L, T, 10000), all(N, ( T = end, counted(L, N) ), A), T = [], counted(L, N) ), A-N,
    [[]-10000]).

% What a call does not look at costs nothing, however large it is, and the work of a call that meets a
% goal of another kind at its end is not done again on each step back. So with 32 times the size each of
% these takes about 32 times as long, not 1,000 times.
work(first, N) :- numlist(1, N, L), again_first(N, L).
work(third, N) :- numlist(1, N, L), again_third(N, L).
work(in_front, N) :- numlist(1, N, L), again_in_front(N, L).
work(boxed, N) :- numlist(1, N, L), again_boxed(N, L, L).
work(condition, N) :- numlist(1, N, L), again_among(N, L).
work(noted, N) :- numlist(1, N, L), again_noted(N, L).
work(rest, N) :- numlist(1, N, L), each_rest(L).
work(looked_up, N) :-
    M is N//8, findall(H-K, ( between(1, M, K), H is K*2654435761 mod 4294967296 ), KVs),
    all_put(KVs, nil, T), forall(( between(1, 8, _), member(H-K, KVs) ), got(T, H, K)).
work(asked, N) :- nb_setval(base, 7), asks_last(N, X), X =:= N+7.
work(noted_back, N) :- notes_last(N, N).
work(stopped, N) :- catch(stops_last(N), bottom, true).
work(large, N) :- large_last(N, X), X > 1<<70.
work(doubled, N) :- grown(N, a, T), depth(T, N).
first([X|_], X).
again_first(0, _) :- !.
again_first(N, L) :- first(L, 1), first(L, X), X =:= 1, M is N-1, again_first(M, L).
again_third(0, _) :- !.
again_third(N, L) :- nth(3, L, X), X =:= 3, M is N-1, again_third(M, L).
again_in_front(0, _) :- !.
again_in_front(N, L) :- joined([a, b], L, [_, _, X|_]), X =:= 1, M is N-1, again_in_front(M, L).
again_boxed(0, _, _) :- !.
again_boxed(N, L, B) :- boxed(L, [K|_]), first(K, X), first(B, X), M is N-1, again_boxed(M, K, B).
again_among(0, _) :- !.
again_among(N, L) :- ( among(2, L) -> \+ \+ among(1, L) ), M is N-1, again_among(M, L).
again_noted(0, _) :- !.
again_noted(N, L) :- nb_setval(last, N), first(L, X), X > 0, M is N-1, again_noted(M, L).
each_rest([]).
each_rest([X|Xs]) :- first([X|Xs], Y), nb_setval(last, Y), each_rest(Xs).
asks_last(0, X) :- nb_getval(base, X).
asks_last(N, X) :- N > 0, M is N-1, asks_last(M, Y), X is Y+1.
notes_last(0, 0).
notes_last(N, X) :- N > 0, M is N-1, notes_last(M, Y), nb_setval(last, N), X is Y+1.
stops_last(0) :- throw(bottom).
stops_last(N) :- N > 0, M is N-1, stops_last(M), M >= 0.
large_last(0, X) :- X is 1<<70.
large_last(N, X) :- N > 0, M is N-1, large_last(M, Y), X is Y+1.

seconds(W, N, S) :- statistics(cputime, A), \+ \+ work(W, N), statistics(cputime, B), S is B-A.
% The faster of two short runs counts. What other work on the machine slows down gets two more trials.
linear(W) :-
    between(1, 3, _), seconds(W, 500, A), seconds(W, 500, B), seconds(W, 16000, C),
    C < 32**1.5 * max(min(A, B), 0.001), !.
law(( clause(work(W, _), _), \+ linear(W) ), W, []).

% Last what makes the system load libraries: a predicate that is missing, and wrappers. A wrapper sees
% every call, also those that a clause of the predicate makes.
missing_later(0, X) :- X = 0.
missing_later(N, X) :- N > 0, nowhere_defined(N, X).
law(( all(X, missing_later(0, X), A), all(X, missing_later(1, X), B),
     all(X, missing_later(-1, X), C) ), [A, B, C],
    [[[0], [error(existence_error(procedure, nowhere_defined/2))], []]]).
law(( wrap_predicate(fib_guard(N, _), counter, W, ( note(N), W )), noted(fib_guard(4, F), L),
     unwrap_predicate(fib_guard/2, counter), noted(fib_guard(4, G), K) ), [F, L, G, K],
    [[3, [4, 3, 2, 1, 0, 1, 2, 1, 0], 3, []]]).
law(( wrap_predicate(summed(_, S), changing, W, ( W, S >= 0 -> true ; S = none )),
     all(S, summed([1, 2], S), A), unwrap_predicate(summed/2, changing),
     all(S, summed([1, 2], S), B) ), A-B, [[3]-[3]]).

:- initialization(( check_laws(functions), halt )).
