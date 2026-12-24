:- module(dcg_basics, [
    white//0, whites//0, blank//0, blanks//0, blanks_to_nl//0, nonblank//1, nonblanks//1,
    eos//0, eol//0, remainder//1, string//1, string_without//2, alpha_to_lower//1,
    digit//1, digits//1, integer//1, float//1, number//1, xdigit//1, xdigits//1, xinteger//1,
    csym//1, prolog_var_name//1, atom//1
]).
:- autoload(library(error)).
:- autoload(library(lists), [memberchk/2, append/3, append/2]).

/* The input can still be unknown, as at the end of a lazy list. Then only an
 * argument that is known tells what to write there. */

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
nonblanks([C|Cs]) --> [C], {nonvar(C), code_type(C, graph)}, !, nonblanks(Cs).
nonblanks([]) --> [].

/* One code more on every retry. */
string([]) --> [].
string([C|Cs]) --> [C], string(Cs).

string_without(Ends, Codes) -->
    {   string(Ends) -> string_codes(Ends, Stops)
    ;   must_be(list_or_partial_list, Ends), Stops = Ends
    },
    until(Stops, Codes).
until(Stops, [C|Cs]) --> [C], {nonvar(C), \+ memberchk(C, Stops)}, !, until(Stops, Cs).
until(_, []) --> [].

/* A letter of either case, as a small one. */
alpha_to_lower(L) --> [C], {nonvar(C) -> code_type(C, alpha), code_type(C, to_upper(L)) ; L = C}.

digit(D) --> [D], {code_type(D, digit)}.
digits([D|Ds]) --> [D], {nonvar(D), code_type(D, digit)}, !, digits(Ds).
digits([]) --> [].
sign([45]) --> [45], !.
sign([]) --> [43], !.
sign([]) --> [].

integer(I) --> {nonvar(I)}, !, {format(codes(Codes), "~d", [I])}, Codes.
integer(I) --> sign(Sign), digits([D|Ds]), {append(Sign, [D|Ds], Codes), number_codes(I, Codes)}.
float(F) --> number(F), {float(F)}.

/* A point belongs to the number only if a digit follows it. After the letter
 * of an exponent there must be one. */
number(N) --> {nonvar(N)}, !, {must_be(number, N), number_codes(N, Codes)}, Codes.
number(N) --> sign(Sign), digits([D|Ds]), fraction(Fraction), exponent(Fraction, Exponent),
    {append([Sign, [D|Ds], Fraction, Exponent], Codes), number_codes(N, Codes)}.
fraction([46,D|Ds]) --> [46], digits([D|Ds]), !.
fraction([]) --> [].
exponent(Fraction, Exponent) -->
    [E], {E == 69 ; E == 101}, !, sign(Sign), digits([D|Ds]),
    {   append(Sign, [D|Ds], Digits),
        ( Fraction == [] -> Exponent = [46,48,69|Digits] ; Exponent = [69|Digits] )
    }.
exponent(_, []) --> [].

/* Hexadecimal digits, each as its value. */
xdigit(W) --> [C], {code_type(C, xdigit(W))}.
xdigits([W|Ws]) --> [C], {\+ (var(C), var(W)), code_type(C, xdigit(W))}, !, xdigits(Ws).
xdigits([]) --> [].
xinteger(I) --> {nonvar(I)}, !, {must_be(integer, I), format(codes(Codes), "~16r", [I])}, Codes.
xinteger(I) --> sign(Sign), xdigits([W|Ws]),
    {positional(Ws, W, N), ( Sign == [] -> I = N ; I is -N )}.
positional([], N, N).
positional([W|Ws], N0, N) :- N1 is 16*N0+W, positional(Ws, N1, N).

csym(Symbol) --> {atom(Symbol)}, !, {atom_codes(Symbol, Codes)}, Codes.
csym(Symbol) --> word(csymf, csym, Symbol).
prolog_var_name(Name) --> {atom(Name)}, !, {atom_codes(Name, Codes)}, Codes.
prolog_var_name(Name) --> word(prolog_var_start, prolog_identifier_continue, Name).
word(First, Next, Atom) -->
    [C], {nonvar(C), code_type(C, First)}, !, word_rest(Next, Cs), {atom_codes(Atom, [C|Cs])}.
word_rest(Type, [C|Cs]) --> [C], {nonvar(C), code_type(C, Type)}, !, word_rest(Type, Cs).
word_rest(_, []) --> [].

/* The codes that write/1 gives for a term. */
atom(Term) --> {var(Term) -> instantiation_error(Term) ; format(codes(Codes), "~w", [Term])}, Codes.
