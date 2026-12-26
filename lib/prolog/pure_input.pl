:- module(pure_input, [phrase_from_file/2, phrase_from_file/3, phrase_from_stream/2, phrase_from_stream/3,
                       stream_to_lazy_list/2, stream_to_lazy_codes/2, stream_to_lazy_chars/2,
                       syntax_error//1, lazy_list_location//1, lazy_list_character_count//1]).
:- autoload(library(error)).
:- autoload(library(option), [option/3]).
:- autoload(library(lists), [append/3]).
:- meta_predicate
    phrase_from_file(//, +), phrase_from_file(//, +, +),
    phrase_from_stream(//, +), phrase_from_stream(//, +, +).

/* A grammar over a file. The list of its characters grows as the grammar
 * looks at it. */
phrase_from_file(Grammar, File) :- phrase_from_file(Grammar, File, []).
phrase_from_file(Grammar, File, Options) :-
    setup_call_cleanup(open(File, read, Stream, Options),
        phrase_from_stream(Grammar, Stream, Options), close(Stream)).
phrase_from_stream(Grammar, Stream) :- phrase_from_stream(Grammar, Stream, []).
phrase_from_stream(Grammar, Stream, Options) :-
    option(as(Type), Options, codes), must_be(oneof([codes,chars]), Type),
    lazy(Type, Stream, List), phrase(Grammar, List).

stream_to_lazy_list(Stream, Codes) :- lazy(codes, Stream, Codes).
stream_to_lazy_codes(Stream, Codes) :- lazy(codes, Stream, Codes).
stream_to_lazy_chars(Stream, Chars) :- lazy(chars, Stream, Chars).

/* The unread end of such a list is a variable with the attribute
 * unread(Stream, Type, Starts, Block). Starts are the positions in the stream
 * where this end and the blocks before it begin, the last one first. Block is
 * what a first look has read here, for the looks after backtracking: a list, or
 * text(String) if all the rest was read at once. Then the stream goes back to the
 * start of the block, if it can. */
lazy(Type, Stream, List) :-
    ( stream_property(Stream, buffer(false)) -> permission_error(create, lazy_list, Stream) ; true ),
    unread(List, Stream, Type, []).
unread(End, Stream, Type, Earlier) :-
    ( stream_property(Stream, position(Start)) -> true ; Start = none ),
    put_attr(End, pure_input, unread(Stream, Type, [Start|Earlier], _)).

attr_unify_hook(End, List) :-
    End = unread(Stream, Type, Starts, Known),
    (   ( var(Known) ; Known = text(_), at_start(Stream, Starts) )
    ->  fill_buffer(Stream), pending(Type, Stream, Block, Rest),
        ( Block == [] -> true ; unread(Rest, Stream, Type, Starts) ),
        nb_linkarg(4, End, Block)
    ;   true
    ),
    arg(4, End, Read), ( Read = text(Text) -> listed(Type, Text, List) ; List = Read ).
pending(codes, Stream, Block, Rest) :- read_pending_codes(Stream, Block, Rest).
pending(chars, Stream, Block, Rest) :- read_pending_chars(Stream, Block, Rest).
at_start(Stream, [Start|_]) :-
    Start \== none, stream_property(Stream, reposition(true)), set_stream_position(Stream, Start).
listed(codes, Text, List) :- string_codes(Text, List).
listed(chars, Text, List) :- string_chars(Text, List).

/* text_to_end(+List, -Text): the text of such a list as a string. What is not
 * read yet does not become a list for it. */
text_to_end(List, Text) :- texts(List, Texts), atomics_to_string(Texts, Text).
texts(List, [Text|Texts]) :-
    '$skip_list'(N, List, End), length(Known, N), append(Known, _, List), !,
    string_codes(Text, Known),
    (   get_attr(End, pure_input, Unread)
    ->  arg(4, Unread, Read),
        (   var(Read)
        ->  arg(1, Unread, Stream), read_string(Stream, _, Rest),
            nb_linkarg(4, Unread, text(Rest)), Texts = [Rest]
        ;   Read = text(Rest) -> Texts = [Rest]
        ;   texts(Read, Texts)
        )
    ;   End == [], Texts = []
    ).

syntax_error(Error) --> lazy_list_location(Location), {throw(error(syntax_error(Error), Location))}.

lazy_list_character_count(Count, List, List) :-
    ahead(List, N, End),
    ( End == [] -> Count = end_of_file-N ; characters(End, N, Count) ).

/* The lines are counted by reading again from the start of the block that has
 * the place, so the stream must be one that can be repositioned. */
lazy_list_location(Location, List, List) :-
    ahead(List, N, End),
    (   End == [] -> Location = end_of_file-N
    ;   characters(End, N, Count), End = unread(Stream, _, Starts, _),
        member(Start, Starts), stream_position_data(char_count, Start, First), First =< Count, !,
        (   First =:= Count -> Position = Start
        ;   stream_property(Stream, position(Here)),
            setup_call_cleanup(set_stream_position(Stream, Start),
                ( skip_characters(First, Count, Stream), stream_property(Stream, position(Position)) ),
                set_stream_position(Stream, Here))
        ),
        stream_position_data(line_count, Position, Line),
        stream_position_data(line_position, Position, Column),
        (   stream_property(Stream, file_name(File)) -> Location = file(File, Line, Column, Count)
        ;   Location = stream(Stream, Line, Column, Count)
        )
    ).
characters(unread(_, _, [Start|_], _), N, Count) :- stream_position_data(char_count, Start, All), Count is All-N.
skip_characters(N0, N, Stream) :-
    ( N0 =:= N -> true ; get_code(Stream, _), N1 is N0+1, skip_characters(N1, N, Stream) ).

/* The number of characters that are read already, and what follows them. */
ahead(List, N, End) :- ahead(List, 0, N, End, List).
ahead(List, N, N, End, _) :- attvar(List), !, get_attr(List, pure_input, End).
ahead(List, N0, N, End, Whole) :- nonvar(List), List = [_|Rest], !, N1 is N0+1, ahead(Rest, N1, N, End, Whole).
ahead(List, N, N, [], _) :- List == [], !.
ahead(_, _, _, _, Whole) :- type_error(lazy_list, Whole).
