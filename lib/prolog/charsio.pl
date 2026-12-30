/* Reading from lists of character codes and writing to them, under the older names. */
:- module(charsio, [
    format_to_chars/3, format_to_chars/4, write_to_chars/2, write_to_chars/3, atom_to_chars/2,
    atom_to_chars/3, number_to_chars/2, number_to_chars/3, read_from_chars/2, read_term_from_chars/3,
    open_chars_stream/2, with_output_to_chars/2, with_output_to_chars/3, with_output_to_chars/4]).
:- autoload(library(codesio)).
:- autoload(library(error), [must_be/2]).
:- meta_predicate
    with_output_to_chars(0, -), with_output_to_chars(0, -, ?), with_output_to_chars(0, -, -, ?).

format_to_chars(Format, Arguments, Codes) :- format_to_codes(Format, Arguments, Codes).
format_to_chars(Format, Arguments, Codes, Tail) :- format_to_codes(Format, Arguments, Codes, Tail).
write_to_chars(Term, Codes) :- write_to_codes(Term, Codes).
write_to_chars(Term, Codes, Tail) :- write_to_codes(Term, Codes, Tail).

atom_to_chars(Atom, Codes) :- atom_codes(Atom, Codes).
atom_to_chars(Atom, Codes, Tail) :- format(codes(Codes, Tail), '~a', [Atom]).
number_to_chars(Number, Codes) :- number_codes(Number, Codes).
number_to_chars(Number, Codes, Tail) :-
    must_be(number, Number), format(codes(Codes, Tail), '~w', [Number]).

read_from_chars([], end_of_file) :- !.
read_from_chars(Codes, Term) :- atom_to_term(Codes, Term, _).
read_term_from_chars(Codes, Term, Options) :- read_term_from_codes(Codes, Term, Options).
open_chars_stream(Codes, Stream) :- open_codes_stream(Codes, Stream).

with_output_to_chars(Goal, Codes) :- with_output_to_codes(Goal, Codes).
with_output_to_chars(Goal, Codes, Tail) :- with_output_to_codes(Goal, Codes, Tail).
with_output_to_chars(Goal, Stream, Codes, Tail) :- with_output_to_codes(Goal, Stream, Codes, Tail).
