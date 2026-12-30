/* Base64: bytes written with 64 signs, four signs for three bytes. */
:- module(base64, [
    base64/2, base64//1, base64url/2, base64url//1, base64_encoded/3, base64_encoded//2]).
:- autoload(library(error), [must_be/2, instantiation_error/1]).
:- autoload(library(option), [option/3]).

/* base64(?Plain, ?Encoded): each character of the plain text is a byte. In URLs and names of files two
 * of the signs are others, and the text is UTF-8. */
base64(Plain, Encoded) :- translated(Plain, Encoded, classic, true, atom, iso_latin_1).
base64url(Plain, Encoded) :- translated(Plain, Encoded, url, true, atom, utf8).

base64_encoded(Plain, Encoded, Options) :-
    signs_and_padding(Options, Signs, Padding), option(as(As), Options, string),
    option(encoding(Encoding), Options, utf8),
    translated(Plain, Encoded, Signs, Padding, As, Encoding).

signs_and_padding(Options, Signs, Padding) :-
    option(charset(Signs), Options, classic), option(padding(Padding), Options, true).

translated(Plain, Encoded, Signs, Padding, As, Encoding) :-
    (   nonvar(Plain)
    ->  string_bytes(Plain, Bytes, Encoding), encoded(Bytes, Signs, Padding, Codes, []),
        string_codes(Text, Codes), as_type(Encoded, Text, As)
    ;   nonvar(Encoded)
    ->  split_string(Encoded, "", "", [Text]), string_codes(Text, Codes),
        decoded(Codes, Signs, Padding, Bytes, []),
        string_bytes(String, Bytes, Encoding), as_type(Plain, String, As)
    ;   instantiation_error(Plain)
    ).

/* A text that is given may be of any type. */
as_type(Given, Text, As) :-
    ( var(As) -> As = atom ; must_be(oneof([atom, string]), As) ),
    (   As == atom -> atom_string(Given, Text)
    ;   var(Given) -> Given = Text
    ;   string_codes(Text, Codes), string_bytes(Given, Codes, utf8)
    ).

/* The same for lists of bytes and codes, which are never the same list. */
base64(Bytes) --> base64_encoded(Bytes, []).
base64url(Bytes) --> base64_encoded(Bytes, [charset(url), padding(false)]).
base64_encoded(Bytes, Options, Codes, Rest) :-
    signs_and_padding(Options, Signs, Padding),
    (   nonvar(Bytes) -> encoded(Bytes, Signs, Padding, Codes, Rest)
    ;   nonvar(Codes) -> decoded(Codes, Signs, Padding, Bytes, Rest)
    ;   Bytes \== Codes, instantiation_error(Bytes)
    ).

/* ----- Encoding ----- */

encoded(Bytes, Signs, Padding, Codes, Rest) :-
    (   Bytes == [] -> Codes = Rest
    ;   signs(Signs, Table), encode(Bytes, Table, Padding, Codes, Rest)
    ).

encode([A|Bytes], Table, Padding, Codes, Rest) :- encode(Bytes, A, Table, Padding, Codes, Rest).
encode([], _, _, Rest, Rest).

encode([B, C|Bytes], A, Table, Padding, [S1, S2, S3, S4|Codes], Rest) :- !,
    V is (A<<16)+(B<<8)+C,
    I1 is ((V>>18) /\ 63)+1, arg(I1, Table, S1), I2 is ((V>>12) /\ 63)+1, arg(I2, Table, S2),
    I3 is ((V>>6) /\ 63)+1, arg(I3, Table, S3), I4 is (V /\ 63)+1, arg(I4, Table, S4),
    encode(Bytes, Table, Padding, Codes, Rest).
encode([B], A, Table, Padding, [S1, S2, S3|End], Rest) :-
    ( Padding = true -> End = [0'=|End1] ; Padding == false, End = End1 ),
    V is (A<<8)+B,
    I1 is ((V>>10) /\ 63)+1, arg(I1, Table, S1), I2 is ((V>>4) /\ 63)+1, arg(I2, Table, S2),
    I3 is ((V<<2) /\ 63)+1, arg(I3, Table, S3), Rest = End1.
encode([], A, Table, Padding, [S1, S2|End], Rest) :-
    ( Padding = true -> End = [0'=, 0'=|End1] ; Padding == false, End = End1 ),
    I1 is ((A>>2) /\ 63)+1, arg(I1, Table, S1), I2 is ((A<<4) /\ 63)+1, arg(I2, Table, S2), Rest = End1.

/* ----- Decoding ----- */

/* Groups of four signs. What does not fill one is left; without padding two or three signs are enough
 * at the end. */
decoded(Codes, Signs, Padding, Bytes, Rest) :-
    (   Codes == [] -> Bytes = [], Rest = []
    ;   values(Signs, Table), ( Padding = true ; Padding = false ), decode(Codes, Table, Padding, Bytes, Rest) -> true
    ).

decode(Codes, Table, Padding, Bytes, Rest) :-
    (   Codes = [A, B, C, D|More]
    ->  (   integer(A), integer(B), integer(C), integer(D),
            I1 is A+1, arg(I1, Table, V1), I2 is B+1, arg(I2, Table, V2),
            I3 is C+1, arg(I3, Table, V3), I4 is D+1, arg(I4, Table, V4),
            V is (V1<<18) \/ (V2<<12) \/ (V3<<6) \/ V4, V >= 0       % a sign without a value has -1
        ->  Byte1 is V>>16, Byte2 is (V>>8) /\ 255, Byte3 is V /\ 255,
            Bytes = [Byte1, Byte2, Byte3|Bytes1]
        ;   padded(A, B, C, D, Table, Padding, Bytes, Bytes1)
        ),
        decode(More, Table, Padding, Bytes1, Rest)
    ;   Padding == false, Codes = [A, B|End], ( End = [] ; End = [_] )
    ->  incomplete(End, A, B, Table, Bytes, []), Rest = []
    ;   Bytes = [], Rest = Codes
    ).

padded(A, B, C, D, Table, Padding, Bytes, Rest) :-
    value(A, Table, _), value(B, Table, _),
    (   D == 0'=, Padding == true
    ->  ( C == 0'= -> End = [] ; End = [C] ), incomplete(End, A, B, Table, Bytes, Rest)
    ;   value(C, Table, _), value(D, Table, _)
    ).

incomplete(End, A, B, Table, [Byte1|Bytes], Rest) :-
    value(A, Table, V1), value(B, Table, V2), Byte1 is (V1<<2) \/ (V2>>4),
    (   End = [C] -> value(C, Table, V3), Byte2 is ((V2<<4) \/ (V3>>2)) /\ 255, Bytes = [Byte2|Rest]
    ;   Bytes = Rest
    ).

value(Code, Table, Value) :-
    (   var(Code) -> instantiation_error(Code)
    ;   integer(Code), I is Code+1, arg(I, Table, Value), Value >= 0 -> true
    ;   throw(error(syntax_error(base64_char(_, Code)), _))
    ).

/* ----- The signs, and what each code stands for ----- */

signs(classic, s(
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
    90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116,
    117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 43, 47)).
signs(url, s(
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
    90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116,
    117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 45, 95)).
signs(openbsd, s(
    46, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
    88, 89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
    115, 116, 117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57)).

values(classic, v(
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 62, -1, -1, -1, 63, 52, 53,
    54, 55, 56, 57, 58, 59, 60, 61, -1, -1, -1, -1, -1, -1, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
    12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, -1, -1, -1, -1, -1, -1, 26, 27, 28, 29, 30,
    31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, -1, -1, -1, -1,
    -1)).
values(url, v(
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 62, -1, 62, -1, 63, 52, 53,
    54, 55, 56, 57, 58, 59, 60, 61, -1, -1, -1, -1, -1, -1, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
    12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, -1, -1, -1, -1, 63, -1, 26, 27, 28, 29, 30,
    31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, -1, -1, -1, -1,
    -1)).
values(openbsd, v(
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 1, 54, 55,
    56, 57, 58, 59, 60, 61, 62, 63, -1, -1, -1, -1, -1, -1, -1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
    14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, -1, -1, -1, -1, -1, -1, 28, 29, 30, 31, 32,
    33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, -1, -1, -1, -1,
    -1)).
