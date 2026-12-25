:- module(gensym, [gensym/2, reset_gensym/0, reset_gensym/1]).

/* The counter of a base is the flag $gs_BASE, where a program can look at it,
 * set it and put it back. */

gensym(Base, Atom) :-
    atom_concat('$gs_', Base, Counter),
    flag(Counter, Last, Last + 1),
    Number is Last + 1,
    atom_concat(Base, Number, Atom).

reset_gensym(Base) :-
    atom_concat('$gs_', Base, Counter),
    flag(Counter, _, 0).

reset_gensym :-
    forall(( current_flag(Counter), atom(Counter), sub_atom(Counter, 0, _, _, '$gs_') ),
           flag(Counter, _, 0)).
