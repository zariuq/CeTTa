/* Kinds of characters, as predicates on their codes. */
:- module(ctypes, [
    is_alnum/1, is_alpha/1, is_ascii/1, is_cntrl/1, is_csym/1, is_csymf/1, is_digit/1, is_digit/3,
    is_endfile/1, is_endline/1, is_graph/1, is_lower/1, is_newline/1, is_newpage/1, is_paren/2,
    is_period/1, is_print/1, is_punct/1, is_quote/1, is_space/1, is_upper/1, is_white/1, to_lower/2,
    to_upper/2, upper_lower/2]).
:- autoload(library(error), [must_be/2]).

is_alnum(C) :- code_type(C, alnum).
is_alpha(C) :- code_type(C, alpha).
is_ascii(C) :- code_type(C, ascii).
is_cntrl(C) :- code_type(C, cntrl).
is_csym(C) :- code_type(C, csym).
is_csymf(C) :- code_type(C, csymf).
is_digit(C) :- code_type(C, digit).
is_endfile(-1).
is_endline(C) :- code_type(C, end_of_line).
is_graph(C) :- code_type(C, graph).
is_lower(C) :- code_type(C, lower).
is_newline(0'\n).
is_newpage(0'\f).
is_period(C) :- code_type(C, period).
is_print(C) :- code_type(C, graph).
is_punct(C) :- code_type(C, punct).
is_quote(C) :- code_type(C, quote).
is_space(C) :- code_type(C, space).
is_upper(C) :- code_type(C, upper).
is_white(C) :- code_type(C, white).

is_paren(0'(, 0')).
is_paren(0'[, 0']).
is_paren(0'{, 0'}).

/* is_digit(?Code, ?Base, ?Weight): the bases are 2 to 36. A digit that is looked for is a small letter
 * from the weight 10 on. */
is_digit(Code, Base, Weight) :- Base == 10, !, code_type(Code, digit(Weight)).
is_digit(Code, Base, Weight) :-
    (   integer(Code)
    ->  ( var(Base) -> true ; between(2, 36, Base) ), ( var(Weight) -> true ; must_be(integer, Weight) ),
        weight(Code, Weight), Low is max(2, Weight+1), between(Low, 36, Base)
    ;   between(2, 36, Base), Highest is Base-1, between(0, Highest, Weight),
        ( var(Code) -> true ; must_be(integer, Code) ),
        ( Weight < 10 -> Code is 0'0+Weight ; Code is 0'a+Weight-10 )
    ).
weight(Code, Weight) :-
    (   Code >= 0'0, Code =< 0'9 -> Weight is Code-0'0
    ;   Code >= 0'a, Code =< 0'z -> Weight is Code-0'a+10
    ;   Code >= 0'A, Code =< 0'Z, Weight is Code-0'A+10
    ).

/* What has no other case is left as it is. */
to_lower(Upper, Lower) :- code_type(Lower, to_lower(Upper)).
to_upper(Lower, Upper) :- code_type(Upper, to_upper(Lower)).

/* upper_lower(?Upper, ?Lower): the two cases of a letter. */
upper_lower(Upper, Lower) :- nonvar(Upper), !, code_type(Lower, lower(Upper)).
upper_lower(Upper, Lower) :- code_type(Upper, upper(Lower)).
