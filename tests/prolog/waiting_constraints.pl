:- use_module(laws).
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Constraints that wait: what wakes them, what a failure takes back, what goes with a copy, and what
 * another module sees when a variable gets its value. */

within(X, Range) :- fd_set(X, S), range_to_fdset(Range, T), fdset_subset(S, T).
domains(Vs, Ds) :- maplist(fd_dom, Vs, Ds).

/* A domain that shrinks without giving a value is news as well, at any distance. */
law(( length(Xs, 60), chain(Xs, #<), Xs = [X|_], last(Xs, Y), X #> 3, fd_inf(Y, L), Y #< 64, X = Z ), L-Z, [63-4]).
law(( [X, Y, Z] ins 0..9, X #< Y, Y #< Z, domains([X, Y, Z], A), Z #\= 9, Z #\= 8, domains([X, Y, Z], B) ), A-B, [[0..7, 1..8, 2..9]-[0..5, 1..6, 2..7]]).
law(( X #= Y+1, Y #= Z+1, X in 5\/9, domains([X, Y, Z], Ds) ), Ds, [[5\/9, 4\/8, 3\/7]]).
/* Constraints can come before the domains, after the values, or between. */
law(( X = 3, Y = 4, X+Y #= Z, X #< Y, all_distinct([X, Y, Z]), X*Y #= W ), Z-W, [7-12]).
law(( X+Y #= Z, X*Y #= W, X = 3, Y = 4 ), Z-W, [7-12]).
law(( X+Y #= 7, X-Y #= 1, [X, Y] ins 0..9, label([X]) ), X-Y, [4-3]).

/* Two variables become one. */
law(( X #< Y, ( X = Y -> R = yes ; R = no ) ), R, [no]).
law(( X in 1..5, Y in 3..9, X #\= 4, X = Y, fd_dom(X, D) ), D, [3\/5]).
law(( X in 1..2, Y in 3..4, ( X = Y -> R = yes ; R = no ) ), R, [no]).
law(( X+Y #= Z, X = Y, Z = 8 ), X, [4]).
law(( X*Y #= Z, X = Y, Z = 49, X #> 0 ), X, [7]).
law(( [X, Y, Z] ins 0..3, sum([X, Y, Z], #=, 7), X = Y, label([X, Z]) ), X-Z, [2-3, 3-1]).
law(( [X, Y, Z] ins 1..3, member(G, [all_different([X, Y, Z]), all_distinct([X, Y, Z])]), \+ ( G, X = Z, label([X, Y]) ) ), yes, [yes, yes]).
law(( B #<==> X #= Y, X = Y ), B, [1]).
law(( X #= Y, X == Y, Y #= 3 ), X, [3]).

/* Unknowns can cancel, at once or when two variables become one. What is left without unknowns is decided where
 * it is met, for there is no domain in which its failure could show later. */
decided(G, R) :- catch(( G -> R = yes ; R = no ), error(E, _), R = E).
law(( member(G, [0*X + 0*Y + 1 #\= 1, 0*X + 0*Y + 2 #\= 1, ( 0*X + 0*Y + Z #\= 1, Z = 1 ), ( 0*X + 0*Y + Z #\= 1, Z = 2 ), X #\= X]), decided(G, R) ), R,
    [no, yes, no, yes, no]).
law(( member(G, [( X #\= Y, X = Y ), ( X #\= Y, Y = X ), ( X - Y + Z #\= 1, X = Y, Z = 1 ), ( X - Y + Z #\= 1, X = Y, Z = 2 ), ( X - Y #\= 0, X = Y ), ( X - Y #= 1, X = Y ),
     ( X - Y + 1 #= 1, X = Y ), ( X #< Y, X = Y ), ( X #=< Y, X = Y )]), decided(G, R) ), R, [no, no, no, yes, no, no, yes, no, yes]).
/* They add up as well. */
law(( member(G, [( X + Y #\= 6, X = Y, X = 3 ), ( X + Y #\= 5, X = Y, X = 3 ), ( X + Y #= 5, X = Y )]), decided(G, R) ), R, [no, yes, no]).
law(( member(G, [1 #< 0, 1 #= 2, 3 #\= 3, ( X + Y #< Z, X = 1, Y = 2, Z = 3 ), ( X + Y #< Z, X = 1, Y = 2, Z = 4 )]), decided(G, R) ), R, [no, no, no, no, yes]).
/* An unknown that has cancelled is still an integer. */
law(( member(G, [( 0*X #= 0, X = a ), ( X - X #= 0, X = a )]), decided(G, R) ), R, [type_error(integer, a), type_error(integer, a)]).

/* A failure takes everything back. */
law(( [X, Y] ins 0..9, X #< Y, ( member(G, [X #> 5, Y #< 3, X = 8, X = Y, sum([X, Y], #=, 3), X #= 2*Y, tuples_in([[X, Y]], [[1, 2]]), label([X, Y])]), once(G), fail ; true ),
      domains([X, Y], Ds), X = 8 ), Ds-Y, [[0..8, 1..9]-9]).
law(( X in 0..9, findall(D, ( member(R, [1..3, 4..6, 20..30, 0]), X in R, fd_dom(X, D) ), Ds), fd_dom(X, E) ), Ds-E, [[1..3, 4..6, 0..0]-(0..9)]).
law(( X in 1..3, catch(( X #\= 2, throw(out) ), out, true), fd_dom(X, D) ), D, [1..3]).
law(( X in 1..3, Y #> X, catch(( Y #> X, Y = a ), error(E, _), true), fd_inf(Y, L), X #> 2, fd_inf(Y, M) ), E/L/M, [type_error(integer, a)/2/4]).

/* Copies carry the constraints with them, and leave the originals alone. */
law(( X in 1..9, X #> Y, copy_term(X-Y, A-B), A = 2, Y = 5, fd_dom(X, D), fd_sup(B, S) ), D-S, [(6..9)-1]).
law(( X in 1..3, X #< Y, copy_term([X, Y], [A, B], Gs), \+ fd_var(A), maplist(call, Gs), A = 3, fd_dom(X, D), fd_inf(B, L) ), D-L, [(1..3)-4]).
law(( X in 1..3, X #< Y, findall(X-Y, member(_, [1, 2]), [A-B, C-_]), A = 3, fd_inf(B, L), fd_dom(C, D) ), L-D, [4-(1..3)]).

/* What another module sees at a binding is a state with all consequences. */
law(( X in 1..3, freeze(X, ( Y #> X, fd_inf(Y, L) )), Z #= X+1, Z #> 3 ), X-L, [3-4]).
law(( X in 1..3, Z #= X+1, W #= Z+1, freeze(X, ( Y #> W, fd_inf(Y, L) )), Z #> 3 ), [X, Z, W, L], [[3, 4, 5, 6]]).
law(( X in 1..3, freeze(X, fail), ( X #> 2 -> R = yes ; R = no ) ), R, [no]).
law(( X in 1..3, freeze(X, Y = X), Y #< 3, ( X #> 2 -> R = yes ; R = no ) ), R, [no]).
law(( [X, Y] ins 1..2, dif(X, Y), X #> 1, Y #\= 1, fail ; true ), yes, [yes]).
law(( X in 1..3, when(ground(X-Y), Z = X/Y), Y #= X*2, X #= 2 ), Z, [2/4]).

/* Circles without a solution come to an end, with infinite domains too. */
law(( X #> Y, Y #> X, X #> 0, ( X in 0..100, fail ; true ) ), yes, [yes]).
law(( length(Xs, 7), forall_ordered(Xs), Xs = [X|_], X #> 0, ( Xs ins 0..50 -> R = yes ; R = no ) ), R, [no]).
forall_ordered(Xs) :- each_above(Xs, Xs).
each_above([], _).
each_above([X|Xs], All) :- above_others(All, X), each_above(Xs, All).
above_others([], _).
above_others([Y|Ys], X) :- ( X == Y -> true ; X #> Y ), above_others(Ys, X).
law(( X #= 2*Y, Y #= X, ( X #> 0, X in 1..100 -> R = yes ; R = no ) ), R, [no]).
law(( X*X #< X, ( X in -5..5 -> R = yes ; R = no ) ), R, [no]).

/* One constraint alone can go round as well, with numbers that outgrow every memory: 1, 2, 4, 16, 65536 and so on.
 * It stays open, and a bound decides it. */
law(( member(G, [X #= 2^X, X #= X*X*X+1, ( X #= 2^Y, Y #= 2^X ), ( X #= Y*Y, Y #= X*X+1 ), ( X #= 2*Y, Y #= 2*X-1, X #\= Y )]), X #>= 2, G,
      ( X #=< 1000 -> R = yes ; R = no ) ), R, [no, no, no, no, no]).
law(( X #= X*X, X in -9..9, label([X]) ), X, [0, 1]).
law(( X #= 2^X-2, X #>= 1, X #=< 1000, label([X]) ), X, [2]).

/* Reading the state. */
law(( fd_var(_) -> R = yes ; R = no ), R, [no]).
law(( X #> 3, fd_inf(X, A), fd_sup(X, B), fd_size(X, C), fd_dom(X, D), ( fd_var(X) -> E = yes ; E = no ) ), [A, B, C, D, E], [[4, sup, sup, 4..sup, yes]]).
law(( fd_inf(3, A), fd_sup(3, B), fd_size(3, C), fd_dom(3, D), fd_degree(3, E), ( fd_var(3) -> F = yes ; F = no ) ), [A, B, C, D, E, F], [[3, 3, 1, 3..3, 0, no]]).
law(( member(G, [true, X in 1..3, X #> Y, ( X #> Y, X #\= Z ), X #= Y+Z, X*Y #= Z, ( X #= Y #<==> _ ), all_different([X, Y]), all_distinct([X, Y]), sum([X, Y, Z], #=, 5)]), G, fd_degree(X, N) ), N,
    [0, 0, 1, 2, 1, 1, 1, 1, 2, 1]).
law(( member(G, [fd_inf(a, _), fd_dom(a, _), fd_size(a, _), fd_degree(a, _)]), catch(G, error(E, _), true) ), E,
    [type_error(integer, a), type_error(integer, a), type_error(integer, a), type_error(integer, a)]).

/* With the flag clpfd_monotonic, a variable in an expression is marked or constrained before. */
marked(G, R) :- setup_call_cleanup(set_prolog_flag(clpfd_monotonic, true), catch(( G -> R = yes ; R = no ), error(E, _), R = E), set_prolog_flag(clpfd_monotonic, false)).
law(( member(G, [_ #= 2, #(_) #= 2, ( X in 1..3, X #= 2 ), ( Y in 1..3, Y #= _ ), sum([_, _], #=, _), sum([_, _], #=, #(_)), ( _ #= 2 #<==> _ ), ( #(_) #= 2 #<==> #(_) ), #\ _, #\ #(_),
     chain([_, _], #<), _ #> 3, element(_, [1, 2], _), ?(_) #= 2, ( Z = 1+1, #(Z) #= 2 )]), marked(G, R) ), R,
    [instantiation_error, yes, yes, instantiation_error, instantiation_error, yes, instantiation_error, yes, instantiation_error, yes, yes, instantiation_error, yes, yes, type_error(integer, 1+1)]).
law(( marked(( #(X) #= #(Y)+ #(Z), copy_term([X, Y, Z], [A, B, C], Gs), maplist(call, Gs), A = 5, B = 2 ), yes) ), C-Gs, [3-[clpfd:(#(2)+ #(3) #= #(5))]]).
law(( marked(( #(P) #<==> ( #(X) #> #(Y) #\/ #(X) #= 3 ), copy_term([P, X, Y], [B, U, V], Gs), maplist(call, Gs), B = 0, U = 2 ), yes), fd_dom(V, D) ), D, [2..sup]).

/* A program can define constraints of its own, as the manual shows. */
:- multifile clpfd:run_propagator/2.
oneground(X, Y, Z) :-
    clpfd:make_propagator(oneground(X, Y, Z), Prop), clpfd:init_propagator(X, Prop), clpfd:init_propagator(Y, Prop), clpfd:trigger_once(Prop).
clpfd:run_propagator(oneground(X, Y, Z), MState) :-
    ( integer(X) -> clpfd:kill(MState), Z = 1 ; integer(Y) -> clpfd:kill(MState), Z = 1 ; true ).
law(( oneground(_, Y, Z), var(Z), Y = 5 ), Z, [1]).
law(( oneground(3, _, Z) ), Z, [1]).
law(( oneground(X, _, Z), X in 1..3, var(Z), X #> 2 ), Z, [1]).

/* Constraints on variables without a domain do not drive each other forever, not even by the gaps in what is possible. */
law(( X #= 3*Y, Z #= 6*X, Z #= Y, Y in -5..5 ), Y, [0]).
law(( 3 #= (Y+Y)*(Y*X) - (X-Y), Y = 3, X in -100..100 ), X, [0]).
law(( 3*Y+X #= 1, X #= -3*Y, Y in 1..5 ), X-Y, []).
law(( 4*X+X #= X, X in -2..2 ), X, [0]).
law(( X #> 2*Y, Y #> 2*X, X #< 0, X in -4..4, label([X, Y]) ), X-Y, [-4 - -7, -4 - -6, -4 - -5, -4 - -4, -4 - -3, -3 - -5, -3 - -4, -3 - -3, -3 - -2, -2 - -3, -2 - -2, -1 - -1]).

:- initialization(( check_laws(waiting_constraints), halt )).
