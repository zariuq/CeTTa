/* Identifiers and their parts: sourceCodeURI consists of source, code and URI. */
:- module(atom, [restyle_identifier/3, identifier_parts/2, join_identifier_parts/3]).
:- autoload(library(error), [instantiation_error/1]).

/* restyle_identifier(+Style, +Identifier0, -Identifier): the same parts in another style. */
restyle_identifier(Style, Identifier0, Identifier) :-
    identifier_parts(Identifier0, Parts), join_identifier_parts(Style, Parts, Identifier).

/* identifier_parts(+Identifier, -Parts): a part ends where a capital follows a small letter and before
 * what is neither a letter nor a digit. Parts that have only capitals keep them. A name of symbols, such
 * as ->, is one part. */
identifier_parts(Identifier, Parts) :-
    ( var(Identifier) -> instantiation_error(Identifier) ; true ),
    atom_codes(Identifier, Codes),
    ( symbols(Codes) -> atom_codes(Part, Codes), Parts = [Part] ; parts(Codes, Parts) ).

symbols([Code]) :- memberchk(Code, `!,;|`), !.
symbols([Code|Codes]) :- code_type(Code, prolog_symbol), ( Codes == [] -> true ; symbols(Codes) ).

parts([], []).
parts([Code|Codes], [Part|Parts]) :-
    code_type(Code, alnum), part(Codes, Code, Letters, Rest0), atom_codes(Part0, [Code|Letters]),
    ( capitals([Code|Letters]) -> Part = Part0 ; downcase_atom(Part0, Part) ),
    between_parts(Rest0, Rest), parts(Rest, Parts).
part([Code|Codes], Before, [Code|Letters], Rest) :-
    code_type(Code, alnum), \+ ( code_type(Code, upper), code_type(Before, lower) ), !,
    part(Codes, Code, Letters, Rest).
part(Rest, _, [], Rest).
between_parts([Code|Codes], Rest) :- \+ code_type(Code, alnum), !, between_parts(Codes, Rest).
between_parts(Rest, Rest).
capitals([]).
capitals([Code|Codes]) :- code_type(Code, upper), capitals(Codes).

/* join_identifier_parts(+Style, +Parts, -Identifier). A style says whether the first part and whether
 * the others get a capital, and what stands between them. */
join_identifier_parts(Style, [Part0|Parts0], Identifier) :-
    style(Style, First, Others, Between),
    capital(First, Part0, Part), each_capital(Parts0, Others, Parts),
    atomic_list_concat([Part|Parts], Between, Identifier).

style('OneTwo', true, true, '').
style(oneTwo, false, true, '').
style(one_two, false, false, '_').
style('One_Two', true, true, '_').
style(style(First, Others, Between), First, Others, Between).

each_capital(Parts, _, _) :- var(Parts), instantiation_error(Parts).
each_capital([], _, []).
each_capital([Part0|Parts0], Others, [Part|Parts]) :-
    capital(Others, Part0, Part), each_capital(Parts0, Others, Parts).
capital(false, Part, Part).
capital(true, Part0, Part) :-
    ( var(Part0) -> instantiation_error(Part0) ; true ),
    atom_codes(Part0, [Code0|Codes]),
    ( code_type(Code0, lower(Code)) -> true ; Code = Code0 ), atom_codes(Part, [Code|Codes]).
