:- module(xsb_setof, [excess_vars/4]).
:- use_module(library(ordsets)).
% The variables of a term without those of another and without those already known.
excess_vars(Term, Bound, Known, Vars) :-
    term_variables(Term, All), term_variables(Bound-Known, Not),
    exclude([V]>>(member(W, Not), W == V), All, New), append(Known, New, Vars0), Vars = Vars0.
