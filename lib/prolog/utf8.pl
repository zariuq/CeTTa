/* UTF-8 as a list of bytes. */
:- module(utf8, [utf8_codes//1]).
:- autoload(library(error)).

/* utf8_codes(?Codes)//: the bytes encode Codes. An unbound rest of Codes
 * becomes what the bytes hold, up to one that does not begin a code or that
 * begins one in more bytes than it needs. */
utf8_codes(Codes) -->
    (   { var(Codes) }
    ->  (   utf8_code(Code)
        ->  { Codes = [Code|Rest] },
            utf8_codes(Rest)
        ;   { Codes = [] }
        )
    ;   { Codes = [Code|Rest] }
    ->  utf8_code(Code),
        utf8_codes(Rest)
    ;   { Codes = [] }
    ).

utf8_code(Code, Bytes, Rest) :-
    nonvar(Code), !,
    must_be(code, Code),
    encoded(Code, Bytes, Rest).
utf8_code(Code, Bytes, Rest) :-
    nonvar(Bytes),
    Bytes = [Byte|Bytes1],
    must_be(integer, Byte),
    (   Byte >= 0, Byte < 0x80
    ->  Code = Byte,
        Rest = Bytes1
    ;   begins(Byte, Code0, More, Least),
        continued(More, Code0, Code, Bytes1, Rest),
        Code >= Least,
        Code =< 0x10ffff
    ).

encoded(Code, [Code|Rest], Rest) :-
    Code < 0x80, !.
encoded(Code, [B1, B2|Rest], Rest) :-
    Code < 0x800, !,
    B1 is 0xc0 \/ Code >> 6,
    B2 is 0x80 \/ (Code /\ 0x3f).
encoded(Code, [B1, B2, B3|Rest], Rest) :-
    Code < 0x10000, !,
    B1 is 0xe0 \/ Code >> 12,
    B2 is 0x80 \/ (Code >> 6 /\ 0x3f),
    B3 is 0x80 \/ (Code /\ 0x3f).
encoded(Code, [B1, B2, B3, B4|Rest], Rest) :-
    B1 is 0xf0 \/ Code >> 18,
    B2 is 0x80 \/ (Code >> 12 /\ 0x3f),
    B3 is 0x80 \/ (Code >> 6 /\ 0x3f),
    B4 is 0x80 \/ (Code /\ 0x3f).

/* The first of several bytes, its bits of the code, how many more there are,
 * and the least code that needs them. */
begins(Byte, Code, 1, 0x80) :- between(0xc0, 0xdf, Byte), !, Code is Byte /\ 0x1f.
begins(Byte, Code, 2, 0x800) :- between(0xe0, 0xef, Byte), !, Code is Byte /\ 0x0f.
begins(Byte, Code, 3, 0x10000) :- between(0xf0, 0xf7, Byte), Code is Byte /\ 0x07.

continued(0, Code, Code, Bytes, Bytes) :- !.
continued(N, Code0, Code, Bytes, Rest) :-
    nonvar(Bytes),
    Bytes = [Byte|Bytes1],
    integer(Byte),
    between(0x80, 0xbf, Byte),
    Code1 is Code0 << 6 \/ (Byte /\ 0x3f),
    N1 is N-1,
    continued(N1, Code1, Code, Bytes1, Rest).
