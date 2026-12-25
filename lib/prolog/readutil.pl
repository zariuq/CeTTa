:- module(read_util, [
    read_line_to_string/2, read_line_to_codes/2, read_line_to_codes/3,
    read_stream_to_codes/2, read_stream_to_codes/3,
    read_file_to_string/3, read_file_to_codes/3, read_file_to_terms/3
]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).

/* The next line without its end, or end_of_file. */
read_line_to_string(Stream, Line) :-
    read_string(Stream, "\n", "\r", End, Text),
    ( End == -1, Text == "" -> Line = end_of_file ; Line = Text ).

read_line_to_codes(Stream, Codes) :-
    read_string(Stream, "\n", "", End, Text),
    ( End == -1, Text == "" -> Codes = end_of_file
    ; End \== -1, string_concat(Line, "\r", Text) -> string_codes(Line, All), Codes = All
    ; string_codes(Text, All), Codes = All ).

/* The next line with its end, as a difference list: empty where the stream ends. */
read_line_to_codes(Stream, Codes, Tail) :-
    read_string(Stream, "\n", "", End, Text),
    ( End == -1 -> Rest = Tail ; Rest = [End|Tail] ),
    string_codes(Text, Line),
    append(Line, Rest, Codes).

read_stream_to_codes(Stream, Codes) :-
    read_string(Stream, _, Text),
    string_codes(Text, All), Codes = All.
read_stream_to_codes(Stream, Codes, Tail) :-
    read_string(Stream, _, Text),
    string_codes(Text, All),
    append(All, Tail, Codes).

/* Options are those of absolute_file_name/3 and open/4, and tail(Tail) for a
 * difference list. */
read_file_to_string(File, Text, Options) :-
    reading(File, Options, Stream, read_string(Stream, _, Text)).
read_file_to_codes(File, Codes, Options) :-
    must_be(list, Options),
    option(tail(Tail), Options, []),
    reading(File, Options, Stream, read_stream_to_codes(Stream, Codes, Tail)).
read_file_to_terms(File, Terms, Options) :-
    must_be(list, Options),
    option(tail(Tail), Options, []),
    reading(File, Options, Stream, terms(Stream, Terms, Tail, Options)).

reading(File, Options, Stream, Goal) :-
    must_be(list, Options),
    absolute_file_name(File, Path, [access(read)|Options]),
    setup_call_cleanup(open(Path, read, Stream, Options), Goal, close(Stream)).

terms(Stream, Terms, Tail, Options) :-
    read_term(Stream, Term, Options),
    ( Term == end_of_file -> Terms = Tail
    ; Terms = [Term|More], terms(Stream, More, Tail, Options) ).
