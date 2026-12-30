/* A stream from whatever names one: a stream, a text, a file or its URL. A program adds its own by
 * clauses for iostream:open_hook/6, which has the arguments of open_any/5 and as the last one the
 * options that are left to do. */
:- module(iostream, [open_any/5, close_any/1]).
:- autoload(library(error), [must_be/2, existence_error/2, instantiation_error/1]).
:- autoload(library(option), [option/2]).
:- autoload(library(uri), [uri_file_name/2]).
:- multifile open_hook/6.

/* open_any(+Name, +Mode, -Stream, -Close, +Options): Name is a stream, stream(Stream), string(Text),
 * file(Path), a URL file:..., something that a hook knows, or else a file as in open/4, which also
 * has the Options. close_any(Close) undoes it: a stream that was there before stays open and gets
 * its encoding back. */
open_any(Name, Mode, Stream, Close, Options) :-
    must_be(list, Options),
    (   var(Name) -> instantiation_error(Name)
    ;   given(Name, Stream0) -> encoded(Options, Stream0, true, Close0)
    ;   Name = string(Text), Mode == read
    ->  must_be(nonvar, Text), open_string(Text, Stream0),
        encoded(Options, Stream0, close(Stream0), Close0)
    ;   path(Name, Path) -> open(Path, Mode, Stream0, Options), Close0 = close(Stream0)
    ;   open_hook(Name, Mode, Stream0, Closing, Options, Left) -> encoded(Left, Stream0, Closing, Close0)
    ;   compound(Name) -> existence_error(source_sink, Name)
    ;   open(Name, Mode, Stream0, Options), Close0 = close(Stream0)
    ),
    Stream = Stream0, Close = Close0.

given(stream(Stream), Stream) :- !, must_be(stream, Stream).
given(Stream, Stream) :- is_stream(Stream).
path(file(Path), Path) :- !, must_be(nonvar, Path).
path(URL, Path) :- ( atom(URL) ; string(URL) ), !, sub_atom(URL, 0, _, _, 'file:'), uri_file_name(URL, Path).

encoded(Options, Stream, Closing, Close) :-
    (   option(encoding(New), Options), stream_property(Stream, encoding(Old)), New \== Old
    ->  set_stream(Stream, encoding(New)),
        ( Closing == true -> Close = set_stream(Stream, encoding(Old)) ; Close = Closing )
    ;   Close = Closing
    ).

/* close_any(+Close): what open_any/5 gave as Close. */
close_any(Close) :- must_be(nonvar, Close), closing(Close), !, call(Close).
closing(true).
closing(close(_)).
closing(close(_, _)).
closing(set_stream(_, encoding(_))).
closing((A,B)) :- closing(A), closing(B).
