/* UTF-8 as a list of bytes. */
:- module(utf8, [utf8_codes//1]).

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

/* Known bytes are read, otherwise those of the code are made. */
utf8_code(Code, Bytes, Rest) :-
    (   nonvar(Bytes), Bytes = [Byte|Bytes1], nonvar(Byte)
    ->  (   Byte < 0x80
        ->  Code = Byte,
            Rest = Bytes1
        ;   begins(Byte, Code0, More, Least),
            continued(More, Code0, Code1, Bytes1, Rest),
            Code1 >= Least,
            Code1 =< 0x10ffff,
            Code = Code1
        )
    ;   nonvar(Code),
        encoded(Code, Bytes, Rest)
    ).

encoded(Code, Bytes, Rest) :-
    (   Code < 0x80
    ->  Bytes = [Code|Rest]
    ;   Code < 0x800
    ->  B1 is 0xc0 \/ Code >> 6,
        B2 is 0x80 \/ (Code /\ 0x3f),
        Bytes = [B1, B2|Rest]
    ;   Code < 0x10000
    ->  B1 is 0xe0 \/ Code >> 12,
        B2 is 0x80 \/ (Code >> 6 /\ 0x3f),
        B3 is 0x80 \/ (Code /\ 0x3f),
        Bytes = [B1, B2, B3|Rest]
    ;   B1 is 0xf0 \/ Code >> 18,
        B2 is 0x80 \/ (Code >> 12 /\ 0x3f),
        B3 is 0x80 \/ (Code >> 6 /\ 0x3f),
        B4 is 0x80 \/ (Code /\ 0x3f),
        Bytes = [B1, B2, B3, B4|Rest]
    ).

/* The first of several bytes, its bits of the code, how many more there are,
 * and the least code that needs them. */
begins(Byte, Code, 1, 0x80) :- Byte /\ 0xe0 =:= 0xc0, !, Code is Byte /\ 0x1f.
begins(Byte, Code, 2, 0x800) :- Byte /\ 0xf0 =:= 0xe0, !, Code is Byte /\ 0x0f.
begins(Byte, Code, 3, 0x10000) :- Byte /\ 0xf8 =:= 0xf0, Code is Byte /\ 0x07.

continued(0, Code, Code, Bytes, Bytes) :- !.
continued(N, Code0, Code, Bytes, Rest) :-
    Bytes = [Byte|Bytes1],
    Byte /\ 0xc0 =:= 0x80,
    Code1 is Code0 << 6 \/ (Byte /\ 0x3f),
    N1 is N-1,
    continued(N1, Code1, Code, Bytes1, Rest).
