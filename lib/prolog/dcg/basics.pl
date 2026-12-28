:- module(dcg_basics, [
    white//0, whites//0, blank//0, blanks//0, blanks_to_nl//0, nonblank//1, nonblanks//1,
    eos//0, eol//0, remainder//1, string//1, string_without//2, alpha_to_lower//1,
    digit//1, digits//1, integer//1, float//1, number//1, xdigit//1, xdigits//1, xinteger//1,
    csym//1, prolog_var_name//1, atom//1
]).
:- autoload(library(error)).
:- autoload(library(lists), [member/2, memberchk/2, append/3, append/2]).

/* A free tail is a place to generate another code, not an end marker.
 * A finite input or output bounds the greedy digit and character rules.
 * With neither bound, a rule can keep generating without returning. */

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
nonblanks([C|Cs]) --> nonblank(C), !, nonblanks(Cs).
nonblanks([]) --> [].

/* One code more on every retry. */
string([]) --> [].
string([C|Cs]) --> [C], string(Cs).

% For closed codes and fresh outputs a bounded scan can use the same
% character set as split_string/4. The relational cases still use
% memberchk/2, including its treatment of open and improper stop lists.
string_without(Ends, Text, Codes, Rest) :-
    '$code_prefix'(Ends, Text, Codes, Rest), !.
string_without(Ends, Text, Codes, Rest) :-
    ( string(Ends) ->
        string_codes(Ends, Stops),
        ( var(Text), ground(Codes), \+attvar(Text) ->
            read_until(Stops,Text,Codes,Rest)
        ; until(Stops,Text,Codes,Rest) )
    ; until(Ends,Text,Codes,Rest) ).
read_until(Stops,[C|Cs],[C|More],Rest) :-
    \+member(C,Stops),!,read_until(Stops,Cs,More,Rest).
read_until(_,[],Rest,Rest).
until(Stops, [C|Cs]) --> [C], { \+ memberchk(C, Stops) }, !, until(Stops, Cs).
until(_, []) --> [].

/* A letter of either case, as a small one. */
alpha_to_lower(L) --> [C], {nonvar(C) -> code_type(C, alpha), code_type(C, to_upper(L)) ; L = C}.

digit(D) --> [D], {code_type(D, digit)}.
digits([D|Ds]) --> digit(D), !, digits(Ds).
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
xdigits([W|Ws]) --> xdigit(W), !, xdigits(Ws).
xdigits([]) --> [].
xinteger(I, Codes, Rest) :- integer(I), !, format(codes(Codes, Rest), "~16r", [I]).
xinteger(I) --> sign(Sign), xdigits(Weights),
    {Weights = [W|Ws], positional(Ws, W, N), ( Sign == [] -> I = N ; I is -N )}.
positional([], N, N).
positional([W|Ws], N0, N) :- N1 is 16*N0+W, positional(Ws, N1, N).

/* A known symbol may be written or read. The two derivations can
 * coincide. A variable name is always compared after maximal reading. */
csym(Symbol) --> {nonvar(Symbol)}, written(Symbol).
csym(Symbol) -->
    [C], {code_type(C, csymf)}, word_rest(csym, Cs),
    {atom_codes(Symbol, [C|Cs])}.
prolog_var_name(Name) -->
    [C], {code_type(C, prolog_var_start)}, !,
    word_rest(prolog_identifier_continue, Cs), {atom_codes(Name, [C|Cs])}.
word_rest(Type, [C|Cs]) -->
    [C], {code_type(C, Type)}, !, word_rest(Type, Cs).
word_rest(_, []) --> [].

/* What write/1 writes of a term, which must have no variables. */
atom(Term) --> {must_be(ground, Term)}, written(Term).
written(Term, Codes, Rest) :- format(codes(Codes, Rest), "~w", [Term]).
