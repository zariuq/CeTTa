% The goals of random_cleanups.pl in a program that gives the argument of a term other values. The
% system then keeps terms in another way.
counts(C) :- C = count(0), nb_setarg(1, C, 1).
:- include(random_cleanups).
