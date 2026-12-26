/* Lists of character codes are printed as text. */
:- module(portray_text, [portray_text/1, set_portray_text/2, set_portray_text/3]).
:- autoload(library(error), [must_be/2, domain_error/2]).

/* value(Key, Value): whether lists are shown so, how many codes a list has to have, and how many are
 * shown at most. */
:- dynamic value/2.
value(enabled, true).
value(min_length, 3).
value(ellipsis, 30).
type(enabled, boolean).
type(min_length, nonneg).
type(ellipsis, nonneg).

portray_text(Shown) :- set_portray_text(enabled, Shown).
set_portray_text(Key, Value) :- set_portray_text(Key, _, Value).
set_portray_text(Key, Old, New) :-
    (   nonvar(Key), type(Key, Type) -> value(Key, Old)
    ;   domain_error(portray_text_option, Key)
    ),
    (   Old == New -> true
    ;   must_be(Type, New), retractall(value(Key, _)), assertz(value(Key, New))
    ).

/* text_code(+Code): printable ASCII and a few others. A program may have more of them. */
:- multifile is_text_code/1.
text_code(Code) :-
    integer(Code),
    (   Code >= 32, Code =< 126 -> true
    ;   memberchk(Code, `\t\n\r`) -> true
    ;   is_text_code(Code) -> true
    ).

:- multifile user:portray/1.
:- dynamic user:portray/1.
user:portray(Codes) :- portray_text:show_text(Codes).

show_text(Codes) :-
    value(enabled, true), '$skip_list'(Length, Codes, Tail), value(min_length, Least), Length >= Least,
    ( var(Tail) -> true ; Tail == [] ), all_text(Length, Codes),
    ( current_prolog_flag(back_quotes, codes) -> Quote = 0'` ; Quote = 0'" ),
    value(ellipsis, Most), put_code(Quote),
    (   Length =< Most -> put_text(Length, Codes, Quote, _)
    ;   Begin is max(0, Most-5), put_text(Begin, Codes, Quote, Rest), write(...),
        Left is Length-Begin-5, passed(Left, Rest, End), put_text(5, End, Quote, _)
    ),
    ( Tail == [] -> true ; put_char('|'), write(Tail) ), put_code(Quote).

all_text(N, Codes) :-
    ( N =:= 0 -> true ; Codes = [Code|Codes1], text_code(Code), N1 is N-1, all_text(N1, Codes1) ).
passed(N, Codes, Rest) :-
    ( N =< 0 -> Rest = Codes ; Codes = [_|Codes1], N1 is N-1, passed(N1, Codes1, Rest) ).
put_text(N, Codes, Quote, Rest) :-
    (   N =:= 0 -> Rest = Codes
    ;   Codes = [Code|Codes1], put_quoted(Code, Quote), N1 is N-1, put_text(N1, Codes1, Quote, Rest)
    ).
put_quoted(Code, Quote) :-
    (   ( Code =:= Quote ; Code =:= 0'\\ ) -> put_char(\), put_code(Code)
    ;   escaped(Code, Letter) -> put_char(\), put_char(Letter)
    ;   put_code(Code)
    ).
escaped(0'\n, n).
escaped(0'\t, t).
escaped(0'\r, r).
