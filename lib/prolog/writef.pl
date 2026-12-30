/* Formatted output as in C-Prolog. */
:- module(writef, [writef/1, writef/2, swritef/2, swritef/3]).
:- autoload(library(apply), [maplist/2]).
:- autoload(library(error), [instantiation_error/1]).

/* A format is an atom, a string or a list of characters. Nothing is written for another term. */
writef(Format) :- writef(Format, []).
writef(Format, Arguments) :-
    ( ( atom(Format) ; string(Format) ) -> string_codes(Format, Codes) ; Codes = Format ),
    put_codes(Codes, Arguments).

swritef(String, Format) :- swritef(String, Format, []).
swritef(String, Format, Arguments) :-
    with_output_to(string(String0), writef(Format, Arguments)), String = String0.

/* What begins like a directive but is none, or lacks its argument, stands for itself. */
put_codes(Format, Arguments) :-
    (   var(Format) -> instantiation_error(Format)
    ;   \+ Format = [_|_] -> true
    ;   Format = [Code|Codes],
        (   Code == 0'\\, special(Codes, Special, Codes1)
        ->  put_code(Special), put_codes(Codes1, Arguments)
        ;   Code == 0'%, directive(Codes, Directive, Codes1), written(Directive, Arguments, Arguments1)
        ->  put_codes(Codes1, Arguments1)
        ;   put_code(Code), put_codes(Codes, Arguments)
        )
    ).

/* special(+Codes, -Code, -Rest): a letter or the decimal number of a character of ASCII. */
special([Code|Codes], Special, Codes) :- special_(Code, Special), !.
special(Codes, Special, Rest) :-
    digits(3, Codes, Digits, Rest), Digits = [_|_], number_codes(Special, Digits), Special < 128.
special_(0'n, 0'\n).
special_(0'l, 0'\n).
special_(0'r, 0'\r).
special_(0't, 0'\t).
special_(0'\\, 0'\\).
special_(0'%, 0'%).

/* digits(+Most, +Codes, -Digits, -Rest) */
digits(Most, Codes, Digits, Rest) :-
    (   Most > 0, Codes = [Digit|Codes1], integer(Digit), Digit >= 0'0, Digit =< 0'9
    ->  Digits = [Digit|Digits1], Most1 is Most-1, digits(Most1, Codes1, Digits1, Rest)
    ;   Digits = [], Rest = Codes
    ).

directive([Code|Codes], Directive, Rest) :-
    (   memberchk(Code, `twqdpnrsf`) -> char_code(Directive, Code), Rest = Codes
    ;   digits(9, [Code|Codes], Digits, [Side0|Rest]), Digits = [_|_], memberchk(Side0, `clr`),
        number_codes(Width, Digits), char_code(Side, Side0), Directive = column(Side, Width)
    ).

/* written(+Directive, +Arguments, -Rest) */
written(t, [Term|Rest], Rest) :- print(Term).
written(p, [Term|Rest], Rest) :- print(Term).
written(w, [Term|Rest], Rest) :- write(Term).
written(q, [Term|Rest], Rest) :- writeq(Term).
written(d, [Term|Rest], Rest) :- write_canonical(Term).
written(n, [Char|Rest], Rest) :- put_char_or_code(Char).
written(r, [Term, Times|Rest], Rest) :- Last is ceiling(Times), forall(between(1, Last, _), write(Term)).
written(s, [Text|Rest], Rest) :- ( var(Text) -> put_code(Text) ; is_list(Text), chars(Text) ).
written(f, Rest, Rest) :- flush_output.
written(column(Side, Width), [Term|Rest], Rest) :-
    ( is_list(Term), maplist(readable, Term) -> string_codes(Text, Term)
    ; with_output_to(string(Text), write(Term))
    ),
    string_length(Text, Length),
    (   Side == c -> Free is max(2, Width-Length), Before is (Free+1)//2, After is Free//2
    ;   Side == l -> Before = 0, After is max(1, Width-Length)
    ;   Before is max(1, Width-Length), After = 0
    ),
    tab(Before), write(Text), tab(After).

/* A list of such codes is taken for a text. */
readable(Code) :- integer(Code), ( Code >= 32, Code < 127 -> true ; Code =:= 9 -> true ; Code =:= 10 ).

chars([]).
chars([Char|Chars]) :- put_char_or_code(Char), chars(Chars).
put_char_or_code(Char) :- ( atom(Char) -> put_char(Char) ; put_code(Char) ).
