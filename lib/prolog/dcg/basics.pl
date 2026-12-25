:- module(dcg_basics, [
    white//0, whites//0, blank//0, blanks//0, blanks_to_nl//0, nonblank//1, nonblanks//1,
    eos//0, eol//0, remainder//1, string//1, string_without//2, alpha_to_lower//1,
    digit//1, digits//1, integer//1, float//1, number//1, xdigit//1, xdigits//1, xinteger//1,
    csym//1, prolog_var_name//1, atom//1
]).
:- autoload(library(error)).
:- autoload(library(lists), [memberchk/2, append/3, append/2]).

/* The input can still be unknown. Then only an argument that is known tells what
 * to write there, and a sequence ends where neither of them goes on. The open end
 * of a lazy list is no such place: it has an attribute, and more is read when it
 * is bound. */
unknown(Codes) :- var(Codes), \+ attvar(Codes).
more(Text, Codes) :- ( unknown(Codes) -> nonvar(Text) ; true ).

eos([], []).
eol --> [10], !.
eol --> [13, 10], !.
eol --> eos.
remainder(Codes, Codes, []).

white --> [C], {nonvar(C), code_type(C, white)}.
whites --> white, !, whites.
whites --> [].
blank --> [C], {nonvar(C), code_type(C, space)}.
blanks --> blank, !, blanks.
blanks --> [].
blanks_to_nl --> [10], !.
blanks_to_nl --> blank, !, blanks_to_nl.
blanks_to_nl --> eos.
nonblank(C) --> [C], {code_type(C, graph)}.
nonblanks(Text, Codes, Rest) :-
    more(Text, Codes), Text = [C|Cs], Codes = [C|More], code_type(C, graph), !,
    nonblanks(Cs, More, Rest).
nonblanks([]) --> [].

/* One code more on every retry. */
string([]) --> [].
string([C|Cs]) --> [C], string(Cs).

string_without(Ends, Codes) -->
    {string(Ends) -> string_codes(Ends, Stops) ; Stops = Ends},
    until(Stops, Codes).
until(Stops, Text, Codes, Rest) :-
    more(Text, Codes), Text = [C|Cs], Codes = [C|More], \+ memberchk(C, Stops), !,
    until(Stops, Cs, More, Rest).
until(_, []) --> [].

/* A letter of either case, as a small one. */
alpha_to_lower(L) --> [C], {nonvar(C) -> code_type(C, alpha), code_type(C, to_upper(L)) ; L = C}.

digit(D) --> [D], {code_type(D, digit)}.
digits(Digits, Codes, Rest) :-
    more(Digits, Codes), Digits = [D|Ds], digit(D, Codes, More), !, digits(Ds, More, Rest).
digits([]) --> [].
some_digits(Digits) --> digits(Digits), {Digits = [_|_]}.
sign([45]) --> [45], !.
sign([]) --> [43], !.
sign([]) --> [].

integer(I, Codes, Rest) :- nonvar(I), !, format(codes(Codes, Rest), "~d", [I]).
integer(I) --> sign(Sign), some_digits(Digits), {append(Sign, Digits, Codes), number_codes(I, Codes)}.
float(F) --> number(F), {float(F)}.

/* A point belongs to the number only if a digit follows it. After the letter
 * of an exponent there must be one. */
number(N, Codes, Rest) :-
    nonvar(N), !, must_be(number, N), number_codes(N, Text), append(Text, Rest, Codes).
number(N) --> sign(Sign), some_digits(Digits), fraction(Fraction), exponent(Fraction, Exponent),
    {append([Sign, Digits, Fraction, Exponent], Codes), number_codes(N, Codes)}.
fraction([46|Digits]) --> [46], some_digits(Digits), !.
fraction([]) --> [].
exponent(Fraction, Exponent) -->
    [E], {E == 69 ; E == 101}, !, sign(Sign), some_digits(Digits),
    {   append(Sign, Digits, Power),
        ( Fraction == [] -> Exponent = [46,48,69|Power] ; Exponent = [69|Power] )
    }.
exponent(_, []) --> [].

/* Hexadecimal digits, each as its value. */
xdigit(W) --> [C], {code_type(C, xdigit(W))}.
xdigits(Weights, Codes, Rest) :-
    more(Weights, Codes), Weights = [W|Ws], xdigit(W, Codes, More), !, xdigits(Ws, More, Rest).
xdigits([]) --> [].
xinteger(I, Codes, Rest) :- integer(I), !, format(codes(Codes, Rest), "~16r", [I]).
xinteger(I) --> sign(Sign), xdigits(Weights),
    {Weights = [W|Ws], positional(Ws, W, N), ( Sign == [] -> I = N ; I is -N )}.
positional([], N, N).
positional([W|Ws], N0, N) :- N1 is 16*N0+W, positional(Ws, N1, N).

/* A word is as long as it can be. If the symbol is known, its text is what
 * comes where the input is unknown. */
csym(Symbol) --> {nonvar(Symbol)}, written(Symbol), !.
csym(Symbol) -->
    word_code(C, Codes), {code_type(C, csymf), Codes = [C|Cs]}, word_rest(csym, Cs),
    {atom_codes(Symbol, Codes)}.
prolog_var_name(Name) -->
    {atom(Name) -> atom_codes(Name, Codes) ; true},
    word_code(C, Codes), {code_type(C, prolog_var_start)}, !, {Codes = [C|Cs]},
    word_rest(prolog_identifier_continue, Cs), {atom_codes(Name, Codes)}.
word_rest(Type, Codes) -->
    word_code(C, Codes), {code_type(C, Type)}, !, {Codes = [C|Cs]}, word_rest(Type, Cs).
word_rest(_, []) --> [].
word_code(C, Text, Codes, Rest) :-
    ( unknown(Codes) -> nonvar(Text), Text = [C|_] ; true ), Codes = [C|Rest].

/* What write/1 writes of a term, which must have no variables. */
atom(Term) --> {must_be(ground, Term)}, written(Term).
written(Term, Codes, Rest) :- format(codes(Codes, Rest), "~w", [Term]).
