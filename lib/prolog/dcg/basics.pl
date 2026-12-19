:- module(dcg_basics, [blanks//0, blanks_to_nl//0, eos//0, string_without//2, number//1]).
:- use_module(library(lists), [memberchk/2, append/3, append/2]).

eos([], []).
blank(C) :- integer(C), (C =:= 32 ; C >= 9, C =< 13).
blanks --> [C], {blank(C)}, !, blanks.
blanks --> [].
blanks_to_nl --> [10], !.
blanks_to_nl --> [C], {blank(C)}, !, blanks_to_nl.

string_without(Ends, Codes) -->
    {(is_list(Ends) -> Stops = Ends ; string_codes(Ends, Stops))},
    until(Stops, Codes).
until(Stops, [C|Cs]) --> [C], {nonvar(C), \+ memberchk(C, Stops)}, !, until(Stops, Cs).
until(_, []) --> [].

% Commit to a decimal point or exponent only if digits follow it.
number(N) --> {nonvar(N)}, !, {number_codes(N, Cs)}, Cs.
number(N) --> sign(Sign), digits([D|Ds]), fraction(Fraction), exponent(Exponent),
    {append([Sign, [D|Ds], Fraction, Exponent], Codes), number_codes(N, Codes)}.
sign([45]) --> [45], !.
sign([]) --> [43], !.
sign([]) --> [].
digit(D) --> [D], {integer(D), D >= 48, D =< 57}.
digits([D|Ds]) --> digit(D), !, digits(Ds).
digits([]) --> [].
fraction([46,D|Ds]) --> [46], digits([D|Ds]), !.
fraction([]) --> [].
exponent([69|Rest]) --> [E], {E == 69 ; E == 101}, sign(Sign), digits([D|Ds]), !,
    {append(Sign, [D|Ds], Rest)}.
exponent([]) --> [].
