:- module(system_numbers, [
    rational/1, rational/3, divmod/4, nth_integer_root_and_remainder/4,
    float_class/2, float_parts/4, bounded_number/3, set_random/1, random_property/1
]).
:- autoload(library(error)).

rational(X) :- number(X), \+ float(X).
rational(X, N, D) :- rational(X), A is numerator(X), B is denominator(X), N = A, D = B.

divmod(Dividend, Divisor, Quotient, Remainder) :-
    must_be(integer, Dividend), must_be(integer, Divisor),
    Q is Dividend div Divisor, R is Dividend mod Divisor,
    Quotient = Q, Remainder = R.

/* The integer nearest to zero whose Nth power leaves a remainder of I's sign. */
nth_integer_root_and_remainder(N, I, Root, Remainder) :-
    must_be(integer, N), must_be(integer, I),
    ( N < 1 -> domain_error(not_less_than_one, N)
    ; N =:= 1 -> X = I
    ; I >= 0 -> root(N, I, X)
    ; N mod 2 =:= 0 -> throw(error(evaluation_error(undefined), _))
    ; Positive is -I, root(N, Positive, Y), X is -Y ),
    R is I - X**N,
    Root = X, Remainder = R.

root(N, I, X) :-
    ( I < 2 -> X = I
    ; Bits is msb(I), N > Bits -> X = 1
    ; Start is 1 << (msb(I) // N + 1), root(N, I, Start, X) ).

/* Newton's method from above: it descends until it has passed the root. */
root(N, I, X0, X) :-
    X1 is ((N-1)*X0 + I // X0**(N-1)) // N,
    ( X1 >= X0 -> X = X0 ; root(N, I, X1, X) ).

float_class(X, Class) :-
    ( float(X) -> true ; must_be(float, X) ),
    A is abs(X),
    ( X =\= X -> C = nan
    ; A =:= inf -> C = infinite
    ; X =:= 0.0 -> C = zero
    ; A < 2.2250738585072014e-308 -> C = subnormal
    ; C = normal ),
    Class = C.

/* X = Mantissa * Base**Exponent with 0.5 =< abs(Mantissa) < 1. */
float_parts(X, Mantissa, Base, Exponent) :-
    ( number(X) -> F is float(X) ; must_be(float, X) ),
    float_class(F, Class),
    ( ( Class == normal ; Class == subnormal ) ->
      R is rational(F), N is numerator(R), D is denominator(R),
      E is msb(abs(N)) - msb(D) + 1,
      ( E >= 0 -> M is float(N rdiv (D << E)) ; M is float((N << -E) rdiv D) )
    ; M = F, E = 0 ),
    Mantissa = M, Base = 2, Exponent = E.

bounded_number(Low, High, X) :-
    ( number(X) -> true ; must_be(number, X) ),
    ( var(Low) -> ( integer(X) -> Low is X-1 ; Low is nexttoward(X, -inf) ) ; true ),
    ( var(High) -> ( integer(X) -> High is X+1 ; High is nexttoward(X, inf) ) ; true ),
    number(Low), number(High), Low < X, X < High.

set_random(Option) :- var(Option), !, instantiation_error(Option).
set_random(seed(Seed)) :- !,
    ( var(Seed) -> instantiation_error(Seed)
    ; Seed == random -> '$host_service'(new_random_state)
    ; integer(Seed) -> State is Seed mod (1 << 63), '$host_service'(set_random_state(State))
    ; type_error(seed, Seed) ).
set_random(state(State)) :- !,
    ( var(State) -> instantiation_error(State)
    ; integer(State) -> '$host_service'(set_random_state(State))
    ; type_error(state, State) ).
set_random(Option) :- compound(Option), !, domain_error(random_option, Option).
set_random(Option) :- type_error(random_option, Option).

random_property(state(State)) :- '$host_service'(random_state(State)).
