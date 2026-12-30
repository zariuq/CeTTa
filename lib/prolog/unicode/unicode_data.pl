/* What the file UnicodeData.txt of the Unicode Standard says of a character. The file is not part of
 * the library. It is looked for as unicode('UnicodeData.txt'), so a program names its folder first:
 *
 *     user:file_search_path(unicode, '/usr/share/unicode').
 *     ?- unicode_property(0'a, general_category(Category)).
 *     Category = 'Ll'.
 *
 * The file has a line for each character. Of a large range, such as the Chinese characters, it
 * names only the first and the last one. */
:- module(unicode_data, [unicode_property/2]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(readutil), [read_line_to_string/2]).

:- dynamic line_of/2, all_lines/0.

/* unicode_property(?Code, ?Property): names are in small letters. */
unicode_property(Code, Property) :-
    ( var(Code) -> true ; must_be(integer, Code) ),
    ( all_lines -> true ; with_mutex(unicode_data, read_once) ),
    line_of(Code, Line), split_string(Line, ";", "", Fields), known(Property, Fields).

known(name(Name), [_,Text|_]) :- downcase_atom(Text, Name).
known(general_category(Category), [_,_,Text|_]) :- atom_string(Category, Text).
known(canonical_combining_class(Class), [_,_,_,Text|_]) :- number_string(Class, Text).
known(bidi_class(Class), [_,_,_,_,Text|_]) :- downcase_atom(Text, Class).
known(decomposition_type(Type), [_,_,_,_,_,Text|_]) :- Text \== "", atom_string(Type, Text).
known(numeric_type_1(Value), [_,_,_,_,_,_,Text|_]) :- value(Text, Value).
known(numeric_type_2(Value), [_,_,_,_,_,_,_,Text|_]) :- value(Text, Value).
known(numeric_type_3(Value), [_,_,_,_,_,_,_,_,Text|_]) :- value(Text, Value).
known(bidi_mirrored(Mirrored), [_,_,_,_,_,_,_,_,_,Text|_]) :- downcase_atom(Text, Mirrored).
known(unicode_1_name(Name), [_,_,_,_,_,_,_,_,_,_,Text|_]) :- Text \== "", downcase_atom(Text, Name).
known(simple_uppercase_mapping(Code), [_,_,_,_,_,_,_,_,_,_,_,_,Text|_]) :- code(Text, Code).
known(simple_lowercase_mapping(Code), [_,_,_,_,_,_,_,_,_,_,_,_,_,Text|_]) :- code(Text, Code).
known(simple_titlecase_mapping(Code), [_,_,_,_,_,_,_,_,_,_,_,_,_,_,Text]) :- code(Text, Code).

/* A number or a fraction such as 1/2, which is the rational number 1r2. */
value(Text, Value) :-
    Text \== "", split_string(Text, "/", "", Parts),
    (   Parts = [Above,Below]
    ->  number_string(A, Above), number_string(B, Below), Value is A rdiv B
    ;   number_string(Value, Text)
    ).
code(Text, Code) :- Text \== "", string_concat("0x", Text, Hexadecimal), number_string(Code, Hexadecimal).

read_once :- all_lines, !.
read_once :-
    absolute_file_name(unicode('UnicodeData.txt'), File, [access(read)]),
    retractall(line_of(_, _)),
    setup_call_cleanup(open(File, read, Stream, [encoding(utf8)]), read_lines(Stream), close(Stream)),
    assertz(all_lines).
read_lines(Stream) :-
    read_line_to_string(Stream, Line),
    (   Line == end_of_file -> true
    ;   sub_string(Line, Before, _, _, ";")
    ->  sub_string(Line, 0, Before, _, First), code(First, Code), assertz(line_of(Code, Line)),
        read_lines(Stream)
    ;   read_lines(Stream)
    ).
