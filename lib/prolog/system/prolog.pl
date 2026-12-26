/* The qualified interface to the prompt's answer projection. */
:- module(prolog, []).
:- meta_predicate translate_bindings(+,-,+,+,:).
:- autoload(library(lists), [member/2]).

/* Print names are assigned on the same copy as the visible and hidden
 * residual goals, so that every occurrence has the same name. */
translate_bindings(Bindings, Shown, Residue, Added, Module:Left) :-
    system_toplevel:answer_parts(Module, Bindings, Residue, Added, Copy, Left),
    findall(Name, member(Name=_, Bindings), Names),
    '$shown_answer'(Copy, Names, context(Residue, Added, Module, Left), Shown).
