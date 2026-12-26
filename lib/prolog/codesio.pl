/* Reading from lists of character codes and writing to them. Where a tail is asked for the list is
 * open and ends in it. */
:- module(codesio, [
    format_to_codes/3, format_to_codes/4, write_to_codes/2, write_to_codes/3, write_term_to_codes/3,
    write_term_to_codes/4, read_from_codes/2, read_term_from_codes/3, open_codes_stream/2,
    with_output_to_codes/2, with_output_to_codes/3, with_output_to_codes/4]).
:- meta_predicate
    with_output_to_codes(0, -), with_output_to_codes(0, -, ?), with_output_to_codes(0, -, -, ?).

format_to_codes(Format, Arguments, Codes) :- format(codes(Codes), Format, Arguments).
format_to_codes(Format, Arguments, Codes, Tail) :- format(codes(Codes, Tail), Format, Arguments).

write_to_codes(Term, Codes) :- format(codes(Codes), '~w', [Term]).
write_to_codes(Term, Codes, Tail) :- format(codes(Codes, Tail), '~w', [Term]).
write_term_to_codes(Term, Codes, Options) :- format(codes(Codes), '~W', [Term, Options]).
write_term_to_codes(Term, Codes, Tail, Options) :- format(codes(Codes, Tail), '~W', [Term, Options]).

/* The text needs no full stop at its end. */
read_from_codes([], Term) :- !, Term = end_of_file.
read_from_codes(Codes, Term) :- atom_to_term(Codes, Term, _).
read_term_from_codes(Codes, Term, Options) :- read_term_from_atom(Codes, Term, Options).
open_codes_stream(Codes, Stream) :- open_string(Codes, Stream).

/* The goal writes to the current output, which is Stream, and has one answer. */
with_output_to_codes(Goal, Codes) :- with_output_to(codes(Codes), Goal).
with_output_to_codes(Goal, Codes, Tail) :- with_output_to(codes(Codes, Tail), Goal).
with_output_to_codes(Goal, Stream, Codes, Tail) :-
    with_output_to(codes(Codes, Tail), ( current_output(Stream), call(Goal) )).
