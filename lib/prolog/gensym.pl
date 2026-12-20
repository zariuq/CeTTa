:- module(gensym, [gensym/2, reset_gensym/0, reset_gensym/1]).
:- dynamic sequence/2.

gensym(Base, Atom) :-
    must_be(atom, Base),
    with_mutex(gensym, next_number(Base,Number)),
    atomic_list_concat([Base,Number], Atom).

next_number(Base,Number) :-
    ( retract(gensym:sequence(Base,Prev)) -> Number is Prev+1 ; Number = 1 ),
    assertz(gensym:sequence(Base,Number)).
reset_gensym :- with_mutex(gensym, retractall(gensym:sequence(_,_))).
reset_gensym(Base) :-
    must_be(atom, Base), with_mutex(gensym, retractall(gensym:sequence(Base,_))).
