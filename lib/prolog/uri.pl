:- module(uri, [
    iri_normalized/2, iri_normalized/3, uri_authority_components/2, uri_authority_data/3,
    uri_components/2, uri_data/3, uri_data/4, uri_edit/3, uri_encoded/3, uri_file_name/2,
    uri_iri/2, uri_is_global/1, uri_normalized/2, uri_normalized/3, uri_normalized_iri/2,
    uri_normalized_iri/3, uri_query_components/2, uri_resolve/3
]).
:- autoload(library(apply), [exclude/3, maplist/3]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(lists), [append/3, last/2, member/2, reverse/2]).
:- autoload(library(process), [process_create/3]).

/* Uniform Resource Identifiers. Inside, a URI is the term uri(Scheme, Authority, Path,
 * Search, Fragment) of strings; a part that is not there is unbound. What stands after
 * the scheme of a URN is its path, whatever it looks like. */


                 /*******************************
                 *            PARTS             *
                 *******************************/

/* parts(+Text, -URI): what the regular expression of RFC 3986 finds. */
parts(Text, uri(Scheme, Authority, Path, Search, Fragment)) :-
    cut_at("#", Text, Text1, Fragment),
    cut_at("?", Text1, Text2, Search),
    (   label(Text2, Scheme0, Text3) -> Scheme = Scheme0 ; Text3 = Text2   ),
    (   Scheme \== "urn", string_concat("//", Text4, Text3)
    ->  split_string(Text4, "/", "", [Authority|_]),
        string_concat(Authority, Path, Text4)
    ;   Path = Text3
    ).

/* cut_at(+Mark, +Text, -Before, -After): the text around the first Mark. */
cut_at(Mark, Text, Before, After) :-
    (   sub_string(Text, Start, 1, Length, Mark)
    ->  sub_string(Text, 0, Start, _, Before), sub_string(Text, _, Length, 0, After)
    ;   Before = Text
    ).

/* label(+Text, -Label, -Rest): Text begins with a name and a colon. */
label(Text, Label, Rest) :-
    split_string(Text, ":/", "", [Label, _|_]), Label \== "",
    string_concat(Label, Rest0, Text), string_concat(":", Rest, Rest0).

/* The path of a URN is the name of a space, if there is one, and a name in it. */
urn_path(Path, Space, Name) :-
    (   label(Path, Space0, Name0) -> Space = Space0, Name = Name0 ; Name = Path   ).

/* joined(+Parts, -Atom): the text of those parts that are there, each with the marks
 * that stand before and after it. */
joined(Parts, Atom) :-
    texts(Parts, Texts), atomic_list_concat(Texts, Atom).

texts([], []).
texts([part(Before, Part, After)|Parts], Texts) :-
    (   var(Part) -> Texts = Texts1 ; Texts = [Before, Part, After|Texts1]   ),
    texts(Parts, Texts1).

uri_atom(uri(Scheme, Authority, Path, Search, Fragment), Atom) :-
    joined([ part("", Scheme, ":"), part("//", Authority, ""), part("", Path, ""),
             part("?", Search, ""), part("#", Fragment, "") ], Atom).

uri_components(URI, Components) :-
    (   given(URI, Text)
    ->  parts(Text, uri(Scheme, Authority, Path, Search, Fragment)),
        (   Scheme == "urn"
        ->  urn_path(Path, Space, Name),
            Kind = urn_components, Parts = [Scheme, Space, Name, Search, Fragment]
        ;   Kind = uri_components, Parts = [Scheme, Authority, Path, Search, Fragment]
        ),
        maplist(atom_if_there, Parts, Atoms),
        Components =.. [Kind|Atoms]
    ;   nonvar(Components), second_part(Components, Before, After)
    ->  Components =.. [_|Parts],
        maplist(string_if_there(uri_components/2), Parts, [Scheme, Second, Path, Search0, Fragment]),
        (   Search0 == "" -> true ; Search = Search0   ),
        joined([ part("", Scheme, ":"), part(Before, Second, After), part("", Path, ""),
                 part("?", Search, ""), part("#", Fragment, "") ], URI)
    ;   no_text(URI, uri_components/2)
    ).

/* What stands before and after the second component. */
second_part(uri_components(_, _, _, _, _), "//", "").
second_part(urn_components(_, _, _, _, _), "", ":").

/* The one letter before a colon is the drive of a file name of DOS. */
uri_is_global(URI) :-
    text(URI, uri_is_global/1, Text),
    label(Text, Scheme, _),
    string_length(Scheme, Length), Length > 1,
    may_stand("+-.", Set), split_string(Scheme, "", Set, [""]).


                 /*******************************
                 *          AUTHORITY           *
                 *******************************/

uri_authority_components(Authority, Components) :-
    (   given(Authority, Text)
    ->  (   sub_string(Text, Start, 1, Length, "@")
        ->  sub_string(Text, 0, Start, _, Before), sub_string(Text, _, Length, 0, After),
            cut_at(":", Before, User, Password)
        ;   After = Text
        ),
        host_and_port(After, Host, PortText),
        maplist(decoded_if_there, [User, Password, Host], [User1, Password1, Host1]),
        (   var(PortText) -> true ; port(PortText, Port)   ),
        Components = uri_authority(User1, Password1, Host1, Port)
    ;   nonvar(Components), Components = uri_authority(User, Password, Host, Port)
    ->  PI = uri_authority_components/2,
        string_if_there(PI, User, User1),
        (   var(User) -> true
        ;   string_if_there(PI, Password, Password1),
            joined([part("", User1, ""), part(":", Password1, "")], Before)
        ),
        string_if_there(PI, Host, Host1),
        (   nonvar(Host1), sub_string(Host1, _, _, _, ":")
        ->  atomic_list_concat(["[", Host1, "]"], Host2)
        ;   Host2 = Host1
        ),
        (   integer(Port) -> Port1 = Port ; string_if_there(PI, Port, Port1)   ),
        joined([part("", Before, "@"), part("", Host2, ""), part(":", Port1, "")], Authority)
    ;   no_text(Authority, uri_authority_components/2)
    ).

/* A colon inside brackets belongs to the address of the host, which is given without
 * them. */
host_and_port(Text, Host, Port) :-
    (   string_concat("[", Text1, Text), cut_at("]", Text1, Address, After), nonvar(After)
    ->  cut_at(":", After, More, Port),
        (   More == "" -> Host = Address
        ;   atomics_to_string(["[", Address, "]", More], Host)
        )
    ;   cut_at(":", Text, Host, Port)
    ).

/* A port is an integer if it looks like one, and 0 if nothing follows the colon. */
port(Text, Port) :-
    split_string(Text, "", " \t\n\v\f\r", [Stripped]),
    (   Text == "" -> Port = 0
    ;   string_concat(_, Stripped, Text), signed(Stripped, Sign, Digits), Digits \== "",
        split_string(Digits, "", "0123456789", [""])
    ->  number_string(Number, Digits), Port is Sign*Number
    ;   decoded(plain, Text, Port)
    ).

signed(Text, Sign, Digits) :-
    (   string_concat("-", Digits, Text) -> Sign = -1
    ;   string_concat("+", Digits, Text) -> Sign = 1
    ;   Sign = 1, Digits = Text
    ).


                 /*******************************
                 *            QUERY             *
                 *******************************/

uri_query_components(Query, Components) :-
    (   given(Query, Text)
    ->  split_string(Text, "=", "", [Name|Texts]),
        query(Texts, Name, Components0),
        Components = Components0
    ;   Components == [] -> Query = ''
    ;   nonvar(Components), Components = [_|_]
    ->  query_texts(Components, "", Texts),
        atomic_list_concat(Texts, Query)
    ;   no_text(Query, uri_query_components/2)
    ).

/* query(+Texts, +Name, -Components): Name stands before the first of the texts between
 * the equal signs of a query. A value goes on up to the next & or ; and may contain an
 * equal sign itself. */
query([], Name, Components) :-
    (   Name == "" -> Components = []
    ;   throw(error(syntax_error(illegal_uri_query), _))
    ).
query([Text|Texts], Name, [NameAtom = Value|Components]) :-
    decoded(plain, Name, NameAtom),
    value([Text|Texts], Parts, Name1, Texts1),
    atomics_to_string(Parts, Value0),
    decoded(query_value, Value0, Value),
    query(Texts1, Name1, Components).

value([Text|Texts], [Part|Parts], Name, Texts1) :-
    split_string(Text, "&;", "", [Part|More]),
    (   More = [_|_]
    ->  string_concat(Part, Rest, Text), sub_string(Rest, 1, _, 0, Name),
        Parts = [], Texts1 = Texts
    ;   Texts = [_|_]
    ->  Parts = ["="|Parts1], value(Texts, Parts1, Name, Texts1)
    ;   Parts = [], Name = "", Texts1 = []
    ).

query_texts(Components, Separator, Texts) :-
    (   nonvar(Components), Components = [Component|Components1]
    ->  name_value(Component, Name, Value),
        encoded_text(query_name, Name, uri_query_components/2, NameText),
        encoded_text(query_value, Value, uri_query_components/2, ValueText),
        Texts = [Separator, NameText, "=", ValueText|Texts1],
        query_texts(Components1, "&", Texts1)
    ;   Texts = []
    ).

name_value(Component, Name, Value) :-
    (   var(Component) -> uninstantiated(uri_query_components/2)
    ;   Component = (Name = Value) -> true
    ;   Component = Name-Value -> true
    ;   compound(Component), compound_name_arguments(Component, Name, [Value]) -> true
    ;   throw(error(type_error(name_value, Component), context(uri:uri_query_components/2, _)))
    ).


                 /*******************************
                 *           RESOLVE            *
                 *******************************/

uri_resolve(URI, Base, Global) :-
    resolved(URI, Base, uri_resolve/3, uri(Scheme, Authority, Path0, Search, Fragment)),
    (   Scheme == "urn" -> Path = Path0 ; without_dots(Path0, Authority, Path)   ),
    uri_atom(uri(Scheme, Authority, Path, Search, Fragment), Global).

/* resolved(+URI, +Base, +PI, -Global): RFC 3986, 5.2.2, but the dots of the path are
 * still there: a normal form reads escapes first. A URN has no path of directories, it
 * is taken as it is. */
resolved(URI, Base, PI, uri(Scheme, Authority, Path, Search, Fragment)) :-
    text(URI, PI, Text),
    parts(Text, uri(Scheme1, Authority1, Path1, Search1, Fragment)),
    (   nonvar(Scheme1)
    ->  Scheme = Scheme1, Authority = Authority1, Path = Path1, Search = Search1
    ;   string_if_there(PI, Base, BaseText),
        (   var(BaseText) -> uninstantiated(PI) ; true   ),
        parts(BaseText, uri(Scheme, Authority2, Path2, Search2, _)),
        (   nonvar(Authority1)
        ->  Authority = Authority1, Path = Path1, Search = Search1
        ;   Path1 == ""
        ->  Authority = Authority2, Path = Path2,
            (   nonvar(Search1) -> Search = Search1 ; Search = Search2   )
        ;   Authority = Authority2, Search = Search1,
            beside(Path1, Authority, Path2, Path3),
            (   Scheme == "urn" -> without_dots(Path3, _, Path) ; Path = Path3   )
        )
    ).

/* beside(+Path, ?Authority, +BasePath, -Path1): Path seen from the directory of BasePath. */
beside(Path, Authority, BasePath, Path1) :-
    (   sub_string(Path, 0, _, _, "/") -> Path1 = Path
    ;   BasePath == "", nonvar(Authority) -> string_concat("/", Path, Path1)
    ;   split_string(BasePath, "/", "", Segments), last(Segments, Name),
        string_concat(Directory, Name, BasePath)
    ->  string_concat(Directory, Path, Path1)
    ).

/* without_dots(+Path, ?Authority, -Path1): RFC 3986, 5.2.4. Two slashes at the start of
 * a path without an authority would be read as one, so a dot stands before them. */
without_dots(Path, Authority, Path1) :-
    split_string(Path, "/", "", Segments),
    (   \+ member(".", Segments), \+ member("..", Segments) -> Path1 = Path
    ;   relative(Segments, Segments1),
        atomic_list_concat(Segments1, /, Atom), atom_string(Atom, Path2),
        (   var(Authority), sub_string(Path2, 0, _, _, "//")
        ->  string_concat("/.", Path2, Path1)
        ;   Path1 = Path2
        )
    ).

relative([Segment|Segments], Segments1) :-
    (   Segment == ".", Segments = [_|_] -> relative(Segments, Segments1)
    ;   memberchk(Segment, [".", ".."]) -> absolute(Segments, [""], Segments1)
    ;   absolute(Segments, [Segment], Segments1)
    ).

/* absolute(+Segments, +Before, -Segments1): Before holds what stands before Segments,
 * the last one first. Dots at the end name a directory. */
absolute([], Before, Segments) :- reverse(Before, Segments).
absolute([Segment|Segments], Before, Segments1) :-
    (   dots(Segment, Before, Before1)
    ->  (   Segments == [] -> Before2 = [""|Before1] ; Before2 = Before1   )
    ;   Before2 = [Segment|Before]
    ),
    absolute(Segments, Before2, Segments1).

dots(".", Before, Before).
dots("..", [_|Before], Before1) :- ( Before == [] -> Before1 = [""] ; Before1 = Before ).


                 /*******************************
                 *        NORMAL FORMS          *
                 *******************************/

/* Three forms: `uri` has escapes for all that is not ASCII, `iri` has none for it, and
 * `plain` leaves the escapes of the text alone. */
uri_normalized(URI, Normal) :- normal(uri, URI, uri_normalized/2, Normal).
iri_normalized(IRI, Normal) :- normal(plain, IRI, iri_normalized/2, Normal).
uri_normalized_iri(URI, Normal) :- normal(iri, URI, uri_normalized_iri/2, Normal).

uri_normalized(URI, Base, Normal) :- normal(uri, URI, Base, uri_normalized/3, Normal).
iri_normalized(IRI, Base, Normal) :- normal(plain, IRI, Base, iri_normalized/3, Normal).
uri_normalized_iri(URI, Base, Normal) :- normal(iri, URI, Base, uri_normalized_iri/3, Normal).

uri_iri(URI, IRI) :-
    (   nonvar(URI) -> normal(iri, URI, uri_iri/2, IRI)
    ;   normal(uri, IRI, uri_iri/2, URI)
    ).

normal(Form, URI, PI, Normal) :-
    text(URI, PI, Text), parts(Text, Parts),
    normal(Parts, Form, Normal).

normal(Form, URI, Base, PI, Normal) :-
    resolved(URI, Base, PI, Parts),
    normal(Parts, Form, Normal).

normal(uri(Scheme, Authority, Path, Search, Fragment), Form, Normal) :-
    (   Scheme == "urn"
    ->  urn_path(Path, Space, Name),
        normal_part(space, Form, Space, Space1), normal_part(name, Form, Name, Name1),
        joined([part("", Space1, ":"), part("", Name1, "")], Path1)
    ;   normal_part(path, Form, Path, Path0), without_dots(Path0, Authority, Path1)
    ),
    normal_part(scheme, Form, Scheme, Scheme1),
    normal_part(authority, Form, Authority, Authority1),
    normal_part(query, Form, Search, Search1),
    normal_part(fragment, Form, Fragment, Fragment1),
    uri_atom(uri(Scheme1, Authority1, Path1, Search1, Fragment1), Normal).

normal_part(Part, Form, Text0, Normal) :-
    (   var(Text0) -> true
    ;   in_one_case(Part, Text0, Text),
        marks_of_normal(Part, Marks, Delimiters),
        may_stand(Marks, Set0), string_concat(Set0, Delimiters, Set1),
        (   Form == uri -> Set = Set1 ; string_concat("%", Set1, Set)   ),
        (   Form == plain -> encoded(Text, Set, Form, Normal)
        ;   pieces(Text, Pieces),
            maplist(normal_piece(Part, Form, Set, Set0), Pieces, Texts),
            atomics_to_string(Texts, Normal)
        )
    ).

/* A delimiter that is written as an escape keeps it: it does not delimit anything. */
normal_piece(Part, Form, Set, _, plain(Text0), Normal) :-
    (   Part == fragment -> blanks_for_plus(Text0, Text) ; Text = Text0   ),
    encoded(Text, Set, Form, Normal).
normal_piece(Part, Form, _, Set, escaped(Text0), Normal) :-
    in_one_case(Part, Text0, Text),
    encoded(Text, Set, Form, Normal).

in_one_case(Part, Text0, Text) :-
    (   memberchk(Part, [scheme, authority, space, name]) -> string_lower(Text0, Text)
    ;   Text = Text0
    ).

marks_of_normal(scheme,    "+-.",              "").
marks_of_normal(authority, "!$&'()*+,-.;=_~",  ":@").
marks_of_normal(path,      "!$&'()*+,-.;=_~",  "/@").
marks_of_normal(query,     "!$'()*,-._~",      "&;=/?@").
marks_of_normal(fragment,  "!$'()*,-._~",      "/?@").
marks_of_normal(space,     "+-.",              "").
marks_of_normal(name,      "!$&'()*+,-.;=_~",  "@").


                 /*******************************
                 *            FIELDS            *
                 *******************************/

uri_data(Field, Components, Data) :-
    (   var(Field) -> field(Field, Components, Data)
    ;   field(Field, Components, Data) -> true
    ).

field(scheme,    uri_components(Scheme, _, _, _, _),    Scheme).
field(authority, uri_components(_, Authority, _, _, _), Authority).
field(path,      uri_components(_, _, Path, _, _),      Path).
field(search,    uri_components(_, _, _, Search, _),    Search).
field(fragment,  uri_components(_, _, _, _, Fragment),  Fragment).
field(scheme,    urn_components(Scheme, _, _, _, _),    Scheme).
field(nid,       urn_components(_, Space, _, _, _),     Space).
field(nss,       urn_components(_, _, Name, _, _),      Name).
field(search,    urn_components(_, _, _, Search, _),    Search).
field(fragment,  urn_components(_, _, _, _, Fragment),  Fragment).

uri_data(Field, Components, Data, New) :-
    must_be(nonvar, Components),
    (   replaced(Components, Field0, Data0, New0), Field0 == Field -> Data = Data0, New = New0
    ;   throw(error(domain_error(uri_field, Field), _))
    ).

replaced(uri_components(_, A, P, Q, F), scheme,    S, uri_components(S, A, P, Q, F)).
replaced(uri_components(S, _, P, Q, F), authority, A, uri_components(S, A, P, Q, F)).
replaced(uri_components(S, A, _, Q, F), path,      P, uri_components(S, A, P, Q, F)).
replaced(uri_components(S, A, P, _, F), search,    Q, uri_components(S, A, P, Q, F)).
replaced(uri_components(S, A, P, Q, _), fragment,  F, uri_components(S, A, P, Q, F)).
replaced(urn_components(S, I, N, _, F), search,    Q, urn_components(S, I, N, Q, F)).
replaced(urn_components(S, I, N, Q, _), fragment,  F, urn_components(S, I, N, Q, F)).

uri_authority_data(user,     uri_authority(User, _, _, _),     User).
uri_authority_data(password, uri_authority(_, Password, _, _), Password).
uri_authority_data(host,     uri_authority(_, _, Host, _),     Host).
uri_authority_data(port,     uri_authority(_, _, _, Port),     Port).

uri_edit(Actions, URI0, URI) :-
    (   var(URI0) -> Components0 = uri_components(_, _, /, _, _)
    ;   uri_components(URI0, Components0)
    ),
    edited(Actions, Components0, Components),
    uri_components(URI, Components).

edited(Actions, Components0, Components) :-
    must_be(nonvar, Actions),
    (   Actions == [] -> Components = Components0
    ;   Actions = [Action|Actions1]
    ->  edited(Action, Components0, Components1), edited(Actions1, Components1, Components)
    ;   memberchk(Actions, [scheme(_), user(_), password(_), host(_), port(_), path(_),
                            search(_), fragment(_)])
    ->  edit(Actions, Components0, Components)
    ;   throw(error(domain_error(uri_edit, Actions), _))
    ).

edit(scheme(Scheme), Components0, Components) :-
    uri_data(scheme, Components0, Scheme, Components).
edit(user(User), Components0, Components) :-
    edit_authority(uri_authority(_, Password, Host, Port), uri_authority(User, Password, Host, Port),
                   Components0, Components).
edit(password(Password), Components0, Components) :-
    edit_authority(uri_authority(User, _, Host, Port), uri_authority(User, Password, Host, Port),
                   Components0, Components).
edit(host(Host), Components0, Components) :-
    edit_authority(uri_authority(User, Password, _, Port), uri_authority(User, Password, Host, Port),
                   Components0, Components).
edit(port(Port), Components0, Components) :-
    edit_authority(uri_authority(User, Password, Host, _), uri_authority(User, Password, Host, Port),
                   Components0, Components).
edit(path(Path), Components0, Components) :-
    uri_data(path, Components0, Path0),
    (   Path0 == '' -> Base = / ; Base = Path0   ),
    uri_normalized(Path, Base, Path1),
    uri_data(path, Components0, Path1, Components).
edit(search(New), Components0, Components) :-
    uri_data(search, Components0, Search0),
    (   var(Search0) -> Old = [] ; uri_query_components(Search0, Old)   ),
    must_be(list, New),
    exclude(replaced_by(New), Old, Kept),
    append(Kept, New, All),
    (   All == [] -> Search = Search0 ; uri_query_components(Search, All)   ),
    uri_data(search, Components0, Search, Components).
edit(fragment(Fragment), Components0, Components) :-
    uri_data(fragment, Components0, Fragment, Components).

edit_authority(Old, New, Components0, Components) :-
    uri_data(authority, Components0, Authority0),
    (   var(Authority0) -> true ; uri_authority_components(Authority0, Old)   ),
    uri_authority_components(Authority, New),
    uri_data(authority, Components0, Authority, Components).

replaced_by(New, Name = _) :-
    member(Component, New), name_value(Component, Name0, _), Name0 == Name, !.

/* A file name becomes an absolute one: a URI has no working directory. */
uri_file_name(URI, File) :-
    (   nonvar(URI)
    ->  uri_components(URI, Components),
        Components = uri_components(Scheme, Authority, Path, _, _), Scheme == file,
        (   var(Authority) -> true
        ;   memberchk(Authority, ['', localhost]) -> true
        ;   own_name(Authority)
        ),
        uri_encoded(path, File0, Path), File = File0
    ;   atomic(File),
        absolute_file_name(File, Absolute), uri_encoded(path, Absolute, Path),
        uri_components(URI, uri_components(file, '', Path, _, _))
    ).

/* own_name(+Host): Host is what this machine calls itself. */
own_name(Host) :-
    tmp_file_stream(File, Stream, [encoding(utf8)]),
    process_create(path(uname), ['-n'], [stdout(stream(Stream))]),
    close(Stream),
    setup_call_cleanup(open(File, read, In, [encoding(utf8)]), read_string(In, "\n", "\r", _, Name),
                       close(In)),
    delete_file(File),
    atom_string(Host, Name).


                 /*******************************
                 *           ESCAPES            *
                 *******************************/

uri_encoded(Component, Value, Encoded) :-
    PI = uri_encoded/3,
    (   var(Component) -> uninstantiated(PI)
    ;   \+ atom(Component), Component \== [] -> wrong_type(atom, Component, PI)
    ;   Component \== query_name, marks(Component, _) -> true
    ;   throw(error(domain_error(uri_component, Component), context(uri:PI, _)))
    ),
    (   nonvar(Value)
    ->  encoded_text(Component, Value, PI, Text), atom_string(Atom, Text), Encoded = Atom
    ;   string_if_there(PI, Encoded, Text), nonvar(Text)
    ->  decoded(Component, Text, Value)
    ;   uninstantiated(PI)
    ).

/* marks(?Component, -Marks): the marks that stand in a component as they are. */
marks(query_value, "!$'()*,-._~/?@").
marks(query_name,  "!$'()*,-._~@&+;=:").
marks(fragment,    "!$'()*,-._~@&+;=:/?").
marks(path,        "!$'()*,-._~@&+;=/").
marks(segment,     "!$'()*,-._~@&+;=").

may_stand(Marks, Set) :-
    string_concat("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", Marks, Set).

encoded_text(Component, Value, PI, Encoded) :-
    (   var(Value) -> uninstantiated(PI)
    ;   atomic(Value), Value \== [] -> atom_string(Value, Text)
    ;   wrong_type(string, Value, PI)
    ),
    marks(Component, Marks), may_stand(Marks, Set),
    encoded(Text, Set, uri, Encoded).

/* encoded(+Text, +Set, +Form, -Encoded): the characters outside of Set are escaped,
 * those that are not ASCII only if Form is `uri`. */
encoded(Text, Set, Form, Encoded) :-
    (   split_string(Text, "", Set, [""]) -> Encoded = Text
    ;   string_codes(Text, Codes), string_codes(Set, Kept),
        escapes(Codes, Kept, Form, Encoded0),
        string_codes(Encoded, Encoded0)
    ).

escapes([], _, _, []).
escapes([Code|Codes], Kept, Form, Encoded) :-
    (   (   Code < 0x80 -> memberchk(Code, Kept) ; Form \== uri   )
    ->  Encoded = [Code|Encoded1]
    ;   utf8_bytes(Code, Bytes), escapes_of_bytes(Bytes, Encoded, Encoded1)
    ),
    escapes(Codes, Kept, Form, Encoded1).

escapes_of_bytes([], Encoded, Encoded).
escapes_of_bytes([Byte|Bytes], [0'%, High, Low|Encoded], Encoded1) :-
    hexadecimal(Byte >> 4, High), hexadecimal(Byte /\ 15, Low),
    escapes_of_bytes(Bytes, Encoded, Encoded1).

hexadecimal(Expression, Digit) :-
    Weight is Expression,
    (   Weight < 10 -> Digit is 0'0 + Weight ; Digit is 0'A - 10 + Weight   ).

utf8_bytes(Code, Bytes) :-
    (   Code < 0x80 -> Bytes = [Code]
    ;   Code < 0x800 -> First is 0xc0 \/ Code >> 6, Bytes = [First|Bytes1], following(1, Code, Bytes1)
    ;   Code < 0x10000 -> First is 0xe0 \/ Code >> 12, Bytes = [First|Bytes1], following(2, Code, Bytes1)
    ;   First is 0xf0 \/ Code >> 18, Bytes = [First|Bytes1], following(3, Code, Bytes1)
    ).

following(Count, Code, Bytes) :-
    (   Count =:= 0 -> Bytes = []
    ;   Count1 is Count-1,
        Byte is 0x80 \/ ((Code >> (6*Count1)) /\ 0x3f), Bytes = [Byte|Bytes1],
        following(Count1, Code, Bytes1)
    ).

/* decoded(+Component, +Text, -Atom): a + stands for a blank only in the value of a query. */
decoded(Component, Text, Atom) :-
    (   Component == query_value -> blanks_for_plus(Text, Text1) ; Text1 = Text   ),
    pieces(Text1, Pieces),
    maplist(arg(1), Pieces, Strings),
    atomic_list_concat(Strings, Atom).

decoded_if_there(Text, Atom) :- ( var(Text) -> true ; decoded(plain, Text, Atom) ).

blanks_for_plus(Text0, Text) :-
    split_string(Text0, "+", "", Texts),
    atomic_list_concat(Texts, ' ', Atom), atom_string(Atom, Text).

/* pieces(+Text, -Pieces): plain(String) for what stands there as it is, escaped(String)
 * for the characters that escapes stand for: their bytes are read as UTF-8, and a byte
 * that belongs to no character of it stands for itself. A % without two hexadecimal
 * digits is a character. */
pieces(Text, [plain(First)|Pieces]) :-
    split_string(Text, "%", "", [First|Texts]),
    pieces_of_escapes(Texts, Pieces).

pieces_of_escapes([], []).
pieces_of_escapes([Text|Texts], Pieces) :-
    (   byte(Text, Byte, Rest)
    ->  adjacent(Rest, Texts, Bytes, Plain, Texts1),
        characters([Byte|Bytes], Codes), string_codes(String, Codes),
        Pieces = [escaped(String), plain(Plain)|Pieces1]
    ;   string_concat("%", Text, Plain), Texts1 = Texts, Pieces = [plain(Plain)|Pieces1]
    ),
    pieces_of_escapes(Texts1, Pieces1).

byte(Text, Byte, Rest) :-
    sub_string(Text, 0, 2, Length, Digits),
    split_string(Digits, "", "0123456789abcdefABCDEF", [""]),
    string_concat("0x", Digits, Number), number_string(Byte, Number),
    sub_string(Text, 2, Length, 0, Rest).

/* adjacent(+Rest, +Texts, -Bytes, -Plain, -Texts1): the bytes of the escapes that follow
 * at once, and the text after the last of them. */
adjacent(Rest, Texts, Bytes, Plain, Texts1) :-
    (   Rest == "", Texts = [Text|Texts0], byte(Text, Byte, Rest0)
    ->  Bytes = [Byte|Bytes0], adjacent(Rest0, Texts0, Bytes0, Plain, Texts1)
    ;   Bytes = [], Plain = Rest, Texts1 = Texts
    ).

characters([], []).
characters([Byte|Bytes], [Code|Codes]) :-
    (   lead(Byte, Bits, Count, Least), rest_of_code(Count, Bytes, Bits, Code0, Bytes0),
        Code0 >= Least, Code0 =< 0x10ffff, \+ between(0xd800, 0xdfff, Code0)
    ->  Code = Code0, Bytes1 = Bytes0
    ;   Code = Byte, Bytes1 = Bytes
    ),
    characters(Bytes1, Codes).

/* lead(+Byte, -Bits, -Count, -Least): Byte begins a character of Count bytes more, which
 * is not below Least. */
lead(Byte, Bits, Count, Least) :-
    (   Byte /\ 0xe0 =:= 0xc0 -> Bits is Byte /\ 0x1f, Count = 1, Least = 0x80
    ;   Byte /\ 0xf0 =:= 0xe0 -> Bits is Byte /\ 0x0f, Count = 2, Least = 0x800
    ;   Byte /\ 0xf8 =:= 0xf0 -> Bits is Byte /\ 0x07, Count = 3, Least = 0x10000
    ).

rest_of_code(Count, Bytes, Code0, Code, Rest) :-
    (   Count =:= 0 -> Code = Code0, Rest = Bytes
    ;   Bytes = [Byte|Bytes1], Byte /\ 0xc0 =:= 0x80,
        Code1 is (Code0 << 6) \/ (Byte /\ 0x3f), Count1 is Count-1,
        rest_of_code(Count1, Bytes1, Code1, Code, Rest)
    ).


                 /*******************************
                 *             TEXT             *
                 *******************************/

/* text(+Text, +PI, -String): a URI may be given as an atom, a string or a list. */
text(Text, PI, String) :- ( given(Text, String) -> true ; no_text(Text, PI) ).

given(Text, String) :-
    (   atom(Text) -> atom_string(Text, String)
    ;   string(Text) -> String = Text
    ;   ( Text == [] ; compound(Text), Text = [_|_] ),
        catch(split_string(Text, "", "", [String]), error(_, _), fail)
    ).

no_text(Text, PI) :-
    (   var(Text) -> uninstantiated(PI)
    ;   Text = [_|_], catch(split_string(Text, "", "", _), error(Formal, _), true), nonvar(Formal)
    ->  throw(error(Formal, context(uri:PI, _)))
    ;   wrong_type(string, Text, PI)
    ).

/* The parts of a URI are atoms or strings. */
string_if_there(PI, Text, String) :-
    (   var(Text) -> true
    ;   ( atom(Text) ; string(Text) ) -> atom_string(Text, String)
    ;   wrong_type(string, Text, PI)
    ).

atom_if_there(Text, Atom) :- ( var(Text) -> true ; atom_string(Atom, Text) ).

uninstantiated(PI) :- throw(error(instantiation_error, context(uri:PI, _))).

wrong_type(Type, Culprit, PI) :- throw(error(type_error(Type, Culprit), context(uri:PI, _))).


/* What library(sandbox) may believe: these only look at text and make text. */
:- multifile sandbox:safe_primitive/1.
sandbox:safe_primitive(uri:iri_normalized(_, _)).
sandbox:safe_primitive(uri:iri_normalized(_, _, _)).
sandbox:safe_primitive(uri:uri_authority_components(_, _)).
sandbox:safe_primitive(uri:uri_components(_, _)).
sandbox:safe_primitive(uri:uri_edit(_, _, _)).
sandbox:safe_primitive(uri:uri_encoded(_, _, _)).
sandbox:safe_primitive(uri:uri_iri(_, _)).
sandbox:safe_primitive(uri:uri_is_global(_)).
sandbox:safe_primitive(uri:uri_normalized(_, _)).
sandbox:safe_primitive(uri:uri_normalized(_, _, _)).
sandbox:safe_primitive(uri:uri_normalized_iri(_, _)).
sandbox:safe_primitive(uri:uri_normalized_iri(_, _, _)).
sandbox:safe_primitive(uri:uri_query_components(_, _)).
sandbox:safe_primitive(uri:uri_resolve(_, _, _)).
