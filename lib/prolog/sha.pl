:- module(crypto_hash, [sha_hash/3, hash_atom/2]).
:- autoload(library(error)).

/* A hash is a list of bytes. */
sha_hash(Data, Hash, Options) :- '$sha_hash'(Data, Hash, Options).

hash_atom(Hash, Atom) :-
    must_be(list(between(0, 255)), Hash),
    hex_codes(Hash, Codes),
    atom_codes(Atom, Codes).
hex_codes([], []).
hex_codes([Byte|Bytes], [High, Low|Codes]) :-
    digit(Byte // 16, High),
    digit(Byte mod 16, Low),
    hex_codes(Bytes, Codes).
digit(Value, Code) :- N is Value, ( N < 10 -> Code is N + 0'0 ; Code is N - 10 + 0'a ).
