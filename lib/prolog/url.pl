/* Addresses of the web: their parts, the escapes in them, and addresses that are relative to others.
 * This is the older library for them, library(uri) is the newer one. */
:- module(url, [
    parse_url/2, parse_url/3, is_absolute_url/1, global_url/3, http_location/2, parse_url_search/2,
    www_form_encode/2, url_iri/2, file_name_to_url/2, set_url_encoding/2]).
:- autoload(library(error), [must_be/2, type_error/2, instantiation_error/1]).
:- autoload(library(lists), [append/3, member/2]).

/* The bytes that an escape stands for: those of UTF-8, or the characters themselves. */
:- dynamic url_encoding/1.
url_encoding(utf8).

set_url_encoding(Old, New) :-
    url_encoding(Old0), Old = Old0, must_be(oneof([utf8, iso_latin_1]), New),
    ( Old0 == New -> true ; retractall(url_encoding(_)), assertz(url_encoding(New)) ).

/* ----- The parts of an address ----- */

/* parse_url(?URL, ?Parts): Parts are protocol(P), user(U), host(H), port(N), path(P), search(Fields)
 * and fragment(F), in this order, each if it is there. */
parse_url(URL, Parts) :-
    (   nonvar(URL) -> atom_codes(URL, Codes), phrase(address(Parts0), Codes), !, Parts = Parts0
    ;   must_be(list, Parts), written(Parts, URL)
    ).

/* Without a protocol it is http, and nothing may follow the path. */
address(Parts) --> scheme(Protocol), !,
    { Parts = [protocol(Protocol)|Parts1] }, of_protocol(Protocol, Parts1).
address([protocol(http)|Parts]) -->
    authority(Parts, Parts1), until([], Codes), { path(Codes, Parts1, []) }.

of_protocol(file, Parts) --> !, "//", location(Parts).
of_protocol(_, Parts) --> "//", !, authority(Parts, Parts1), location(Parts1).
of_protocol(_, Parts) --> location(Parts).

scheme(Protocol) -->
    [C], { C < 128, code_type(C, alpha) }, scheme_codes(Cs), ":",
    { atom_codes(Protocol0, [C|Cs]), downcase_atom(Protocol0, Protocol) }.
scheme_codes([C|Cs]) -->
    [C], { C < 128, ( code_type(C, alnum) ; memberchk(C, `+-.`) ) }, !, scheme_codes(Cs).
scheme_codes([]) --> [].

authority(Parts0, Parts) -->
    until(`/?#`, Codes),
    {   (   append(User, [0'@|Codes1], Codes)
        ->  decoded(User, path, U), \+ memberchk(0'@, Codes1), Parts0 = [user(U)|Parts1]
        ;   Codes1 = Codes, Parts0 = Parts1
        ),
        (   append(Host, [0':|Port], Codes1)
        ->  Port = [_|_], \+ ( member(C, Port), \+ code_type(C, digit) ), number_codes(N, Port),
            Parts2 = [port(N)|Parts]
        ;   Host = Codes1, Parts2 = Parts
        ),
        decoded(Host, host, H), Parts1 = [host(H)|Parts2]
    }.

location(Parts) --> until(`?#`, Path), { path(Path, Parts, Parts1) }, after_path(Parts1).
after_path(Parts) -->
    (   "?" -> until(`#`, Codes), { fields(Codes, Fields), Parts = [search(Fields)|Parts1] }
    ;   { Parts = Parts1 }
    ),
    (   "#"
    ->  until([], Codes2), { decoded(Codes2, search, Fragment), Parts1 = [fragment(Fragment)] }
    ;   { Parts1 = [] }
    ).

path(Codes, [path(Path)|Parts], Parts) :- ( Codes == [] -> Path = (/) ; decoded(Codes, path, Path) ).

/* All codes up to one of Ends. */
until(Ends, Codes) --> [C], { \+ memberchk(C, Ends) }, !, { Codes = [C|Cs] }, until(Ends, Cs).
until(_, []) --> [].

/* The fields of a form: Name=Value, or a name alone. */
fields(Codes, Fields) :-
    phrase(until(`&;`, First), Codes, Rest), field(First, Field), Fields = [Field|Fields1],
    ( Rest = [_|More] -> fields(More, Fields1) ; Fields1 = [] ).
field(Codes, Field) :-
    (   phrase(until(`=`, Name), Codes, [_|Value])
    ->  decoded(Name, form, N), decoded(Value, form, V), Field = (N=V)
    ;   decoded(Codes, form, Field)
    ).

/* decoded(+Codes, +Where, -Atom) fails if a code may not stand there as it is. */
decoded(Codes, Where, Atom) :-
    bytes(Codes, Where, Bytes), string_bytes(String, Bytes, utf8), atom_string(Atom, String).

bytes([], _, []).
bytes([C|Cs], Where, Bytes) :-
    (   C == 0'%
    ->  hexadecimal(Cs, Byte, Cs1), one_line_end(Byte, Cs1, Cs2, Byte1), Bytes = [Byte1|Bytes1]
    ;   C == 0'+ -> Cs2 = Cs, Bytes = [0'\s|Bytes1]
    ;   may_stand(C, Where), Cs2 = Cs, Bytes = [C|Bytes1]
    ),
    bytes(Cs2, Where, Bytes1).

/* The two codes at the end of a line are one in Prolog. */
one_line_end(0'\r, [0'%|Cs0], Cs, Byte) :- hexadecimal(Cs0, 0'\n, Cs1), !, Cs = Cs1, Byte = 0'\n.
one_line_end(Byte, Cs, Cs, Byte).

hexadecimal([A, B|Cs], Byte, Cs) :- code_type(A, xdigit(X)), code_type(B, xdigit(Y)), Byte is X*16+Y.

may_stand(C, Where) :-
    integer(C), C > 32, C < 127, \+ memberchk(C, `"<>#\\^\`{|}`),
    ( Where == host -> \+ memberchk(C, `:[]?`) ; Where == path -> \+ memberchk(C, `[]?`) ; true ).

/* ----- Writing an address ----- */

written(Parts, URL) :-
    (   memberchk(protocol(Protocol), Parts)
    ->  must_be(atomic, Protocol), atomic_list_concat([Protocol, ':'], Start)
    ;   Protocol = http, Start = ''
    ),
    ( memberchk(path(Path), Parts) -> escaped(Path, path, Path1) ; Path1 = '' ),
    (   Protocol == file -> atomic_list_concat([Start, '//', Path1], URL)
    ;   (   memberchk(user(User), Parts) -> escaped(User, user, User1), atom_concat(User1, @, User2)
        ;   User2 = ''
        ),
        ( memberchk(host(Host), Parts) -> escaped(Host, form, Host1) ; Host1 = '' ),
        (   memberchk(port(Port), Parts), must_be(number, Port), Port =\= 80
        ->  atom_concat(:, Port, Port1)
        ;   Port1 = ''
        ),
        written_search(Parts, Search),
        (   memberchk(fragment(Fragment), Parts)
        ->  escaped(Fragment, form, F), atom_concat(#, F, Fragment1)
        ;   Fragment1 = ''
        ),
        atomic_list_concat([Start, '//', User2, Host1, Port1, Path1, Search, Fragment1], URL)
    ).

written_search(Parts, Search) :-
    (   memberchk(search(Fields), Parts), Fields \== []
    ->  Fields = [_|_], written_fields(Fields, Text), atom_concat(?, Text, Search)
    ;   Search = ''
    ).

written_fields(Fields, Text) :-
    must_be(list, Fields), written_all(Fields, Texts), atomic_list_concat(Texts, &, Text).
written_all([], []).
written_all([Field|Fields], [Text|Texts]) :- written_field(Field, Text), written_all(Fields, Texts).

written_field(Field, _) :- var(Field), !, instantiation_error(Field).
written_field(Name=Value, Text) :- !,
    escaped(Name, form, N), escaped(Value, form, V), atomic_list_concat([N, =, V], Text).
written_field(Field, Text) :- compound(Field), !,
    compound_name_arguments(Field, Name, [Value]), written_field(Name=Value, Text).
written_field(Name, Text) :- escaped(Name, form, Text).

/* escaped(+Text, +Where, -Atom): every code that may not stand there, and every one whose meaning there
 * would be another, becomes the escapes of its bytes. */
escaped(Text, Where, Atom) :-
    (   var(Text) -> instantiation_error(Text)
    ;   ( atomic(Text), Text \== [] ; is_list(Text) ) -> atomic_codes(Text, Codes)
    ;   must_be(codes, Text)
    ),
    url_encoding(Encoding), escapes(Codes, Where, Encoding, Escaped), atom_codes(Atom, Escaped).
atomic_codes(Text, Codes) :-
    ( is_list(Text) -> must_be(codes, Text), Codes = Text ; atom_codes(Text, Codes) ).

escapes([], _, _, []).
escapes([C|Cs], Where, Encoding, Escaped) :-
    (   kept(C, Where) -> Escaped = [C|Escaped1]
    ;   C =:= 0'\n -> append(`%0D%0A`, Escaped1, Escaped)
    ;   C =:= 0'\r, Cs = [0'\n|_] -> Escaped = Escaped1
    ;   bytes_of(C, Encoding, Bytes), escapes_of(Bytes, Escaped, Escaped1)
    ),
    escapes(Cs, Where, Encoding, Escaped1).

bytes_of(C, Encoding, Bytes) :-
    (   C < 128 -> Bytes = [C]
    ;   Encoding == utf8 -> string_codes(S, [C]), string_bytes(S, Bytes, utf8)
    ;   C < 256 -> Bytes = [C]
    ;   throw(error(representation_error(url_character), _))
    ).
escapes_of([], Escaped, Escaped).
escapes_of([Byte|Bytes], Escaped0, Escaped) :-
    A is Byte>>4, B is Byte /\ 15, code_type(X, xdigit(A)), code_type(Y, xdigit(B)), !,
    Escaped0 = [0'%, X, Y|Escaped1], escapes_of(Bytes, Escaped1, Escaped).

kept(C, Where) :-
    C < 128, ( code_type(C, alnum) -> true ; memberchk(C, `-._~`) -> true ; also_kept(Where, C) ).
also_kept(user, 0':).
also_kept(path, C) :- memberchk(C, `/:,+`).
also_kept(iri, C) :- memberchk(C, `/:?#&=`).

/* ----- Addresses that are relative to others ----- */

/* is_absolute_url(+URL): it begins with a protocol. One letter is taken for the drive of a file. */
is_absolute_url(URL) :-
    (   var(URL) -> instantiation_error(URL)
    ;   atomic(URL), URL \== [] -> atom_codes(URL, Codes)
    ;   type_error(atom, URL)
    ),
    phrase(scheme(Protocol), Codes, _), !, atom_length(Protocol, N), N > 1.

/* parse_url(?URL, +Base, ?Parts): Base is an address or the list of its parts, with a path. To make
 * an address of Parts, what they lack is taken from the address Base. */
parse_url(URL, Base, Parts) :-
    (   var(URL) -> completed(Parts, Base, All), written(All, URL)
    ;   is_absolute_url(URL) -> parse_url(URL, Parts)
    ;   base_parts(Base, BaseParts), atom_codes(URL, Codes),
        phrase(relative(BaseParts, Parts0), Codes), !, Parts = Parts0
    ).
base_parts(Base, Parts) :-
    (   var(Base) -> instantiation_error(Base)
    ;   atomic(Base) -> parse_url(Base, Parts)
    ;   Base = [_|_], must_be(list, Base), memberchk(path(_), Base), Parts = Base
    ).

completed(Parts, Base, All) :-
    atom_codes(Base, _), parse_url(Base, BaseParts), must_be(list, Parts),
    (   memberchk(path(Path0), Parts)
    ->  whole_path(Path0, BaseParts, Path), append([path(Path)|Parts], BaseParts, All)
    ;   append(Parts, BaseParts, All)
    ).

whole_path(Path0, Base, Path) :-
    (   sub_atom(Path0, 0, _, _, /) -> Path = Path0
    ;   memberchk(path(BasePath), Base), from_place(BasePath, Path0, Path)
    ).

/* Another host, another path, or a path from the place of the base. */
relative(Base, Parts) --> "//", !,
    { memberchk(protocol(Protocol), Base) -> true ; Protocol = http },
    { Parts = [protocol(Protocol)|Parts1] },
    authority(Parts1, Parts2), location(Parts2).
relative(Base, Parts) -->
    until(`?#`, Codes),
    {   \+ ( phrase(until(`/`, First), Codes, _), memberchk(0':, First) ),
        decoded(Codes, path, Path0), whole_path(Path0, Base, Path),
        without_location(Base, Path, Parts, Parts1)
    },
    after_path(Parts1).

without_location([], Path, [path(Path)|Parts], Parts).
without_location([Part|Base], Path, Parts0, Parts) :-
    (   ( Part = path(_) ; Part = search(_) ; Part = fragment(_) ) -> Parts0 = Parts1
    ;   Parts0 = [Part|Parts1]
    ),
    without_location(Base, Path, Parts1, Parts).

/* Each ../ at the beginning goes up a directory, as long as there is one. */
from_place(Base, Path0, Path) :- place(Base, Place), up(Place, Path0, Path).
place(Path, Place) :-
    (   sub_atom(Path, B, 1, A, /), sub_atom(Path, _, A, 0, Last), \+ sub_atom(Last, _, _, _, /)
    ->  N is B+1, sub_atom(Path, 0, N, _, Place)
    ;   Place = ''
    ).
up(Place, Path0, Path) :-
    (   sub_atom(Path0, 0, 3, _, '../'), atom_concat(Below, /, Place), Below \== ''
    ->  sub_atom(Path0, 3, _, 0, Path1), place(Below, Place1), up(Place1, Path1, Path)
    ;   atom_concat(Place, Path0, Path)
    ).

/* global_url(+URL, +Base, -Global) */
global_url(URL, Base, Global) :-
    (   is_absolute_url(URL)
    ->  (   sub_atom(URL, _, _, _, '%')
        ->  ( parse_url(URL, Parts) -> written(Parts, Global0), result(Global0, Global) ; illegal(URL) )
        ;   Global = URL
        )
    ;   sub_atom(URL, 0, _, _, #) -> atom_codes(Base, _), atom_concat(Base, URL, Global)
    ;   sub_atom(URL, 0, _, _, //), atom_codes(Base, _), protocol_of(Base, Protocol)
    ->  atomic_list_concat([Protocol, :, URL], Global)
    ;   parse_url(URL, Base, Parts) -> written(Parts, Global0), result(Global0, Global)
    ;   illegal(URL)
    ).
protocol_of(Base, Protocol) :- base_parts(Base, Parts), memberchk(protocol(Protocol), Parts).
illegal(URL) :- throw(error(syntax_error(illegal_url), URL)).

/* http_location(?Parts, ?Location): path, search and fragment alone. The fragment is not sent to a
 * server, so it is not written. */
http_location(Parts, Location) :-
    (   nonvar(Parts)
    ->  must_be(list, Parts),
        ( memberchk(path(Path), Parts) -> escaped(Path, path, Path1) ; Path1 = '' ),
        written_search(Parts, Search), atom_concat(Path1, Search, Location1), result(Location1, Location)
    ;   ( is_list(Location) -> Codes = Location ; atom(Location), atom_codes(Location, Codes) ),
        ( Codes = [C|_] -> memberchk(C, `/?#`) ; true ),
        phrase(location(Parts), Codes), !
    ).

/* A given address may be of another kind of text. */
result(Atom, Text) :- atom_codes(Atom, Codes), atom_codes(Text, Codes).

/* ----- Forms, and texts with escapes ----- */

parse_url_search(Text, Fields) :-
    (   ( atomic(Text) -> atom_codes(Text, Codes) ; is_list(Text), must_be(ground, Text), Codes = Text )
    ->  ( Fields == [] -> Codes == [] ; fields(Codes, Fields0), Fields = Fields0 )
    ;   written_fields(Fields, Atom), atom_codes(Atom, Codes), Text = Codes
    ).

/* What is no escape stands for itself here. */
www_form_encode(Value, Encoded) :-
    (   atomic(Value) -> atom_codes(Value, _), escaped(Value, form, Encoded)
    ;   atom_codes(Encoded, Codes), form_bytes(Codes, Bytes), plain_text(Bytes, Value)
    ).
form_bytes([], []).
form_bytes([C|Cs], [Byte|Bytes]) :-
    (   C =:= 0'%, hexadecimal(Cs, Byte0, Cs1) -> one_line_end(Byte0, Cs1, Cs2, Byte)
    ;   Cs2 = Cs, ( C =:= 0'+ -> Byte = 0'\s ; Byte = C )
    ),
    form_bytes(Cs2, Bytes).

/* Bytes, unless there are characters beyond them. */
plain_text(Bytes, Text) :-
    (   member(Byte, Bytes), Byte > 255 -> Codes = Bytes
    ;   string_bytes(String, Bytes, utf8), string_codes(String, Codes)
    ),
    atom_codes(Text, Codes).

/* url_iri(?URL, ?IRI): an IRI has the characters themselves. */
url_iri(URL, IRI) :-
    (   nonvar(URL)
    ->  (   sub_atom(URL, _, _, _, '%')
        ->  atom_codes(URL, Codes), phrase(plain(Plain), Codes), !, atom_codes(IRI, Plain)
        ;   IRI = URL
        )
    ;   atom_codes(IRI, _), escaped(IRI, iri, URL)
    ).
plain(Plain) --> escaped_bytes(Bytes), { Bytes \== [] }, !,
    { valid_text(Bytes, Codes), append(Codes, Plain1, Plain) }, plain(Plain1).
plain([C|Cs], [C|Rest0], Rest) :- !, ( C =\= 0'% -> C < 128 ; \+ Rest0 = [_, _|_] ), plain(Cs, Rest0, Rest).
plain([]) --> [].
escaped_bytes([Byte|Bytes]) --> "%", [A, B], { hexadecimal([A, B], Byte, []) }, !, escaped_bytes(Bytes).
escaped_bytes([]) --> [].
valid_text(Bytes, Codes) :-
    string_bytes(String, Bytes, utf8), string_bytes(String, Bytes1, utf8), Bytes1 == Bytes,
    string_codes(String, Codes).

/* file_name_to_url(?File, ?URL): the name is taken as it is. */
file_name_to_url(File, URL) :-
    (   nonvar(File) -> absolute_file_name(File, Path), atom_concat('file://', Path, URL)
    ;   atom_concat('file://', File, URL)
    ).
