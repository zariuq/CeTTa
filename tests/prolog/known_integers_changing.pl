% The same where the arguments of terms can be assigned. The system keeps variables in another way then.
:- dynamic assigns/1.
assigns(T) :- setarg(1, T, b).
:- include(known_integers).
