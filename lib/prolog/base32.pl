/* Base32: bytes written with 32 signs, eight signs for five bytes. */
:- module(base32, [base32/2, base32//1]).
:- autoload(library(error), [instantiation_error/1]).
:- autoload(library(lists), [append/3]).

/* base32(?Plain, ?Encoded): each character of the plain text is a byte. */
base32(Plain, Encoded) :-
    (   nonvar(Plain)
    ->  atom_codes(Plain, Bytes), encoded(Bytes, Codes), atom_codes(Encoded, Codes)
    ;   nonvar(Encoded)
    ->  atom_codes(Encoded, Codes), decoded(Codes, Bytes, []), atom_codes(Plain, Bytes)
    ;   instantiation_error(Plain)
    ).

/* The same for lists of bytes and codes. */
base32(Bytes, Codes, Rest) :-
    (   nonvar(Bytes) -> encoded(Bytes, Codes0), append(Codes0, Rest, Codes)
    ;   nonvar(Codes) -> decoded(Codes, Bytes, Rest)
    ;   instantiation_error(Bytes)
    ).

/* ----- Encoding ----- */

encoded(Bytes, Codes) :- signs(Signs), encode(Bytes, Signs, Codes).

encode([], _, []).
encode([A|Bytes], Signs, Codes) :- encode(Bytes, A, Signs, Codes).

encode([B, C, D, E|Bytes], A, Signs, [S1, S2, S3, S4, S5, S6, S7, S8|Codes]) :- !,
    V is ((A /\ 255)<<32) \/ ((B /\ 255)<<24) \/ ((C /\ 255)<<16) \/ ((D /\ 255)<<8) \/ (E /\ 255),
    I1 is (V>>35)+1, arg(I1, Signs, S1), I2 is ((V>>30) /\ 31)+1, arg(I2, Signs, S2),
    I3 is ((V>>25) /\ 31)+1, arg(I3, Signs, S3), I4 is ((V>>20) /\ 31)+1, arg(I4, Signs, S4),
    I5 is ((V>>15) /\ 31)+1, arg(I5, Signs, S5), I6 is ((V>>10) /\ 31)+1, arg(I6, Signs, S6),
    I7 is ((V>>5) /\ 31)+1, arg(I7, Signs, S7), I8 is (V /\ 31)+1, arg(I8, Signs, S8),
    encode(Bytes, Signs, Codes).
encode(End, A, Signs, Codes) :-
    (   End = [] -> Full = [0, 0, 0, 0], Count = 2
    ;   End = [B] -> Full = [B, 0, 0, 0], Count = 4
    ;   End = [B, C] -> Full = [B, C, 0, 0], Count = 5
    ;   End = [B, C, D], Full = [B, C, D, 0], Count = 7
    ),
    encode(Full, A, Signs, Codes0), filled(Codes0, Count, Codes).
filled([], _, []).
filled([Code0|Codes0], Count, [Code|Codes]) :-
    ( Count > 0 -> Code = Code0 ; Code = 0'= ),
    Count1 is Count-1, filled(Codes0, Count1, Codes).

/* ----- Decoding ----- */

/* Groups of eight signs. What does not fill one is left. */
decoded(Codes, Bytes, Rest) :- values(Values), decode(Codes, Values, Bytes, Rest).

decode(Codes, Values, Bytes, Rest) :-
    (   Codes = [S1, S2, S3, S4, S5, S6, S7, S8|More]
    ->  value(S1, Values, V1), value(S2, Values, V2),
        High is (V1<<35) \/ (V2<<30), group(S3, S4, S5, S6, S7, S8, Values, High, Bytes, Bytes1),
        decode(More, Values, Bytes1, Rest)
    ;   Bytes = [], Rest = Codes
    ).

group(S3, S4, S5, S6, S7, S8, Values, High, [A|Bytes], Rest) :-
    A is High>>32,
    (   value(S3, Values, V3)
    ->  value(S4, Values, V4), V is High \/ (V3<<25) \/ (V4<<20),
        B is (V>>24) /\ 255, Bytes = [B|Bytes1], group(S5, S6, S7, S8, Values, V, Bytes1, Rest)
    ;   [S3, S4, S5, S6, S7, S8] == `======`, Bytes = Rest
    ).
group(S5, S6, S7, S8, Values, High, Bytes, Rest) :-
    (   value(S5, Values, V5)
    ->  C is ((High \/ (V5<<15))>>16) /\ 255, Bytes = [C|Bytes1],
        (   value(S6, Values, V6)
        ->  value(S7, Values, V7), V is High \/ (V5<<15) \/ (V6<<10) \/ (V7<<5),
            D is (V>>8) /\ 255, Bytes1 = [D|Bytes2],
            (   value(S8, Values, V8) -> E is (V /\ 255) \/ V8, Bytes2 = [E|Rest]
            ;   S8 == 0'=, Bytes2 = Rest
            )
        ;   [S6, S7, S8] == `===`, Bytes1 = Rest
        )
    ;   [S5, S6, S7, S8] == `====`, Bytes = Rest
    ).

value(Sign, Values, Value) :-
    ( integer(Sign) -> I is Sign+1, arg(I, Values, Value), Value >= 0 ; var(Sign), instantiation_error(Sign) ).

/* ----- The signs, and what each code stands for ----- */

signs(s(
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
    90, 50, 51, 52, 53, 54, 55)).
values(v(
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    26, 27, 28, 29, 30, 31, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
    12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1)).
