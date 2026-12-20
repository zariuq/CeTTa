:- module(crypto_hash, [sha_hash/3, hash_atom/2]).

sha_hash(Data, Hash, Options) :-
    must_be(list, Options), options(Options, sha1, utf8, Algorithm, Encoding),
    '$host_service'(sha_hash(Algorithm, Encoding, Data, Hash)).

options([], A, E, A, E).
options([Opt|Rest], A, E, Method, Encoding) :-
    ( var(Opt) -> throw(error(instantiation_error,_))
    ; Opt = algorithm(B) -> options(Rest, B, E, Method, Encoding)
    ; Opt = encoding(F) -> options(Rest, A, F, Method, Encoding)
    ; options(Rest, A, E, Method, Encoding) ).

hash_atom(Hash, Atom) :- hex_codes(Hash, Codes), atom_codes(Atom, Codes).
hex_codes([], []).
hex_codes([B|Bs], [H,L|Rest]) :-
    between(0, 255, B), Hi is B // 16, Lo is B mod 16,
    digit(Hi, H), digit(Lo, L), hex_codes(Bs, Rest).
digit(N, Code) :- ( N < 10 -> Code is N+48 ; Code is N+87 ).
