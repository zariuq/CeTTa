:- module(fastrw, [fast_write/1, fast_write/2, fast_read/1, fast_read/2, fast_write_to_string/3]).
:- use_module(library(lists), [append/3]).

fast_write(Term) :- current_output(Stream), fast_write(Stream, Term).
fast_write(Stream, Term) :- system:fast_write(Stream, Term).
fast_read(Term) :- current_input(Stream), fast_read(Stream, Term).
fast_read(Stream, Term) :- system:fast_read(Stream, Term).
fast_write_to_string(Term, Bytes, Tail) :-
    fast_term_serialized(Term, Data), string_codes(Data, Codes), append(Codes, Tail, Bytes).
