/* Tables in text: each line is a record, with a comma or another separator between its fields
 * (RFC 4180). In Prolog a record is a term such as row(a, 1). */
:- module(csv, [
    csv//1, csv//2, csv_options/2, csv_read_file/2, csv_read_file/3, csv_read_file_row/3,
    csv_read_row/3, csv_read_stream/3, csv_write_file/2, csv_write_file/3, csv_write_stream/3]).
:- autoload(library(error), [must_be/2, domain_error/2, instantiation_error/1]).
:- autoload(library(option), [option/2]).
:- autoload(library(lists), [reverse/2]).

/* csv(?Rows, +Options)//: ground rows are written, others are read, to the end of the text. */
csv(Rows) --> csv(Rows, []).
csv(Rows, Options) -->
    { csv_options(How, Options) }, ( { ground(Rows) } -> written(Rows, How) ; read(Rows, How) ).

read(Rows, How, Codes, Rest) :- text(Codes, Text), rows(Text, How, Rows0), Rows = Rows0, Rest = [].

/* A list that is read from a file as it is needed has to be read to its end. */
text(Codes, Text) :-
    (   is_list(Codes) -> string_codes(Text, Codes)
    ;   '$skip_list'(_, Codes, End), attvar(End), get_attr(End, pure_input, _)
    ->  pure_input:text_to_end(Codes, Text)
    ;   to_end(Codes), string_codes(Text, Codes)
    ).
to_end(Codes) :-
    (   var(Codes), \+ attvar(Codes) -> instantiation_error(Codes)
    ;   Codes = [_|Codes1] -> to_end(Codes1)
    ;   Codes = []
    ).

written(Rows, How, Codes, Rest) :-
    texts(Rows, How, Texts), atomic_list_concat(Texts, Text),
    with_output_to(codes(Codes, Rest), write(Text)).
texts([], _, []).
texts([Row|Rows], How, [Line, "\r\n"|Texts]) :- line(Row, How, Line), texts(Rows, How, Texts).

/* ----- Options ----- */

/* csv_options(-How, +Options): How is
 *   csv(Separator, Blanks, Values, Functor, Arity, Match, Quotes, Start, Special)
 * where Separator is a string, Blanks what is taken away at both ends of a field, Values is by_name if
 * a field becomes what name/2 makes of it, and Special has all characters because of which a field is
 * written in quotes. */
csv_options(How, Options) :-
    (   Options == [] -> How = csv(",", "", by_name, row, _, true, true, _, ",\"\r\n")
    ;   nonvar(Options), functor(Options, csv, 9) -> How = Options
    ;   must_be(list, Options),
        ( option(separator(Code), Options) -> must_be(integer, Code) ; Code = 0', ),
        ( Code >= 0 -> string_codes(Separator, [Code]) ; Separator = "" ),
        string_concat(Separator, "\"\r\n", Special),
        last_given(Options, strip, boolean, false, Strip),
        ( Strip == true -> Blanks = " \t" ; Blanks = "" ),
        last_given(Options, ignore_quotes, boolean, false, Ignore),
        ( ( Ignore == true ; Code == 0'" ) -> Quotes = false ; Quotes = true ),
        last_given(Options, convert, boolean, true, Convert),
        last_given(Options, case, oneof([down, preserve, up]), preserve, Case),
        ( Convert == true, Case == preserve -> Values = by_name ; Values = values(Convert, Case) ),
        last_given(Options, functor, atom, row, Functor),
        last_given(Options, arity, integer, _, Arity),
        last_given(Options, match_arity, boolean, true, Match),
        last_given(Options, skip_header, atom, _, Start),
        How = csv(Separator, Blanks, Values, Functor, Arity, Match, Quotes, Start, Special)
    ).

last_given(Options, Name, Type, Default, Value) :-
    functor(Option, Name, 1), last_of(Options, Option, none, Found),
    ( Found = is(Value0) -> must_be(Type, Value0), Value = Value0 ; Value = Default ).
last_of([], _, Found, Found).
last_of([Option|Options], Like, Found0, Found) :-
    ( \+ Option \= Like -> arg(1, Option, Value), Found1 = is(Value) ; Found1 = Found0 ),
    last_of(Options, Like, Found1, Found).

/* Files whose name ends in .tsv have tabs between the fields. */
file_options(File, Options, How) :-
    (   is_list(Options), \+ option(separator(_), Options), file_name_extension(_, Extension, File),
        downcase_atom(Extension, tsv)
    ->  csv_options(How, [separator(0'\t)|Options])
    ;   csv_options(How, Options)
    ).

/* ----- Reading ----- */

csv_read_file(File, Rows) :- csv_read_file(File, Rows, []).
csv_read_file(File, Rows, Options) :-
    file_options(File, Options, How),
    setup_call_cleanup(open(File, read, In, Options), read_string(In, _, Text), close(In)),
    rows(Text, How, Rows0), Rows = Rows0.

csv_read_stream(Stream, Rows, Options) :-
    csv_options(How, Options), read_string(Stream, _, Text), rows(Text, How, Rows0), Rows = Rows0.

/* csv_read_file_row(+File, -Row, +Options): the records one after the other. The option line(Line)
 * counts them. */
csv_read_file_row(File, Row, Options) :-
    file_options(File, Options, How),
    ( option(line(Line), Options) -> ( var(Line) -> true ; must_be(integer, Line) ) ; true ),
    setup_call_cleanup(open(File, read, In, Options), file_row(In, How, Line, Row), close(In)).
file_row(In, How, Line, Row) :-
    between(1, infinite, N),
    ( csv_read_row(In, Row0, How), Row0 \== end_of_file -> true ; !, fail ),
    ( Line == N -> ! ; true ), Row = Row0, Line = N.

/* csv_read_row(+Stream, -Row, +How): the first record says how many fields the next ones have that are
 * read with the same options. In a field each end of a line is a newline. */
csv_read_row(Stream, Row, Options) :-
    csv_options(How, Options), read_row(Stream, How, newline, Row0), Row = Row0.

/* read_row(+In, +How, +Ends, -Row): Ends is newline, or same if the ends of the lines in a field are to
 * stay as they are. It fails where quotes are not closed, or where something else than a separator or
 * the end of the line follows them. */
read_row(In, How, Ends, Row) :-
    text_line(In, Line, End),
    (   End == end, Line == "" -> Row = end_of_file
    ;   How = csv(Separator, Blanks, Values, Functor, Arity, Match, Quotes, _, _),
        ( Quotes == true -> split_string(Line, "\"", "", [Text|Texts]) ; Texts = [] ),
        (   Texts == [] -> plain_fields(Line, Separator, Blanks, Values, Fields)
        ;   split_string(Text, Separator, "", Pieces),
            fields(Pieces, Texts, [], from(Separator, Blanks, Values, In, End, Ends), Fields)
        ),
        row(Functor, Fields, Arity, Match, Row)
    ).

row(Functor, Fields, Arity, Match, Row) :-
    Row =.. [Functor|Fields],
    (   functor(Row, _, Arity) -> true
    ;   Match == false -> true
    ;   functor(Row, _, Found), domain_error(row_arity(Arity), Found)
    ).

/* text_line(+In, -Line, -End): End is the end of the line, or end at the end of the stream. */
text_line(In, Line, End) :- read_string(In, "\r\n", "", Code, Line), line_end(Code, In, End).
line_end(0'\n, _, "\n").
line_end(0'\r, In, End) :- ( peek_code(In, 0'\n) -> get_code(In, _), End = "\r\n" ; End = "\r" ).
line_end(-1, _, end).

/* rows(+Text, +How, -Rows): the records of a text, which is split into its lines at once if it has no
 * quotes. */
rows(Text0, How, Rows) :-
    How = csv(Separator, Blanks, Values, Functor, Arity, Match, Quotes, Start, _),
    ( var(Start) -> Text = Text0 ; without_header(Start, Text0, Text) ),
    (   Quotes == true, sub_string(Text, _, 1, _, "\"")
    ->  setup_call_cleanup(open_string(Text, In), all_rows(In, How, Rows), close(In))
    ;   lines_of(Text, [Line|Lines]),
        plain_rows(Lines, Line, Separator, Blanks, Values, Functor, Arity, Match, Rows)
    ).

/* Leading lines that begin with Start, and then the empty ones. */
without_header(Start, Text0, Text) :-
    string_length(Start, N),
    setup_call_cleanup(open_string(Text0, In),
        ( comments(N, Start, In), empties(In), read_string(In, _, Text) ), close(In)).
comments(N, Start, In) :-
    (   N > 0, peek_string(In, N, Text), string_concat(Start, _, Text)
    ->  text_line(In, _, _), comments(N, Start, In)
    ;   true
    ).
empties(In) :-
    (   peek_code(In, Code), ( Code == 0'\n ; Code == 0'\r ) -> text_line(In, _, _), empties(In)
    ;   true
    ).

/* A line ends in a newline, a return or both. */
lines_of(Text, Lines) :-
    (   sub_string(Text, _, 1, _, "\r")
    ->  atomic_list_concat(Parts, "\r\n", Text), atomic_list_concat(Parts, "\n", Text1),
        split_string(Text1, "\r\n", "", Lines)
    ;   split_string(Text, "\n", "", Lines)
    ).

/* plain_rows(+Lines, +Line, ...): the records from Line on. What follows the last end of a line is one
 * only if it is not empty. */
plain_rows([], Line, Separator, Blanks, Values, Functor, Arity, Match, Rows) :-
    (   Line == "" -> Rows = []
    ;   plain_rows([""], Line, Separator, Blanks, Values, Functor, Arity, Match, Rows)
    ).
plain_rows([Next|Lines], Line, Separator, Blanks, Values, Functor, Arity, Match, [Row|Rows]) :-
    plain_fields(Line, Separator, Blanks, Values, Fields), row(Functor, Fields, Arity, Match, Row),
    plain_rows(Lines, Next, Separator, Blanks, Values, Functor, Arity, Match, Rows).

plain_fields(Line, Separator, Blanks, Values, Fields) :-
    split_string(Line, Separator, Blanks, Texts),
    ( Values == by_name -> names(Texts, Fields) ; values(Texts, Values, Fields) ).

/* The records of a text with quotes, one after the other. */
all_rows(In, How, Rows) :-
    read_row(In, How, same, Row),
    (   Row == end_of_file -> Rows = []
    ;   Rows = [Row|Rows1], catch(findall(Next, next_row(In, How, Next), Rows1), no_record, fail)
    ).
next_row(In, How, Row) :-
    repeat, ( read_row(In, How, same, Row0) -> true ; throw(no_record) ),
    ( Row0 == end_of_file -> !, fail ; Row = Row0 ).

/* The values of the fields: numbers, where the text is one, and atoms. */
names([], []).
names([Text|Texts], [Name|Names]) :- name(Name, Text), names(Texts, Names).
values([], _, []).
values([Text|Texts], Values, [Field|Fields]) :-
    value(Values, Text, Field), values(Texts, Values, Fields).
value(by_name, Text, Field) :- name(Field, Text).
value(values(Convert, Case), Text, Field) :-
    ( Convert == true -> name(Field0, Text) ; atom_string(Field0, Text) ),
    (   ( number(Field0) ; Case == preserve ) -> Field = Field0
    ;   Case == down -> downcase_atom(Field0, Field)
    ;   upcase_atom(Field0, Field)
    ).

/* fields(+Pieces, +Texts, +Before, +From, -Fields): the rest of a record. The line is split at the
 * quotes into Texts, and what stands before the next quote at the separators into Pieces. Before has
 * the parts of the present field, the last one first: a quote opens a field only at its beginning. */
fields([Piece|Pieces], Texts, Before, From, Fields) :-
    (   Pieces = [_|_]
    ->  Fields = [Field|Fields1], plain(Before, Piece, From, Field),
        fields(Pieces, Texts, [], From, Fields1)
    ;   Texts == [] -> Fields = [Field], plain(Before, Piece, From, Field)
    ;   Before == [], Piece == "" -> quoted(Texts, [], From, Fields)
    ;   Texts = [Text|Texts1], arg(1, From, Separator), split_string(Text, Separator, "", Pieces1),
        fields(Pieces1, Texts1, ["\"", Piece|Before], From, Fields)
    ).

/* The first of the texts stands in quotes. Two quotes there are one. If they are not closed in this
 * line, the field goes on in the next one. */
quoted([Text|Texts], Before, From, Fields) :-
    (   Texts == []
    ->  From = from(Separator, Blanks, Values, In, End, Ends), End \== end,
        ( Ends == same -> New = End ; New = "\n" ),
        text_line(In, Line, End1), split_string(Line, "\"", "", Texts1),
        quoted(Texts1, [New, Text|Before], from(Separator, Blanks, Values, In, End1, Ends), Fields)
    ;   Texts = [""|Texts1], Texts1 = [_|_] -> quoted(Texts1, ["\"", Text|Before], From, Fields)
    ;   Fields = [Field|Fields1], joined(Before, Text, Text1),
        arg(3, From, Values), value(Values, Text1, Field), Texts = [After|Texts1],
        (   After == "" -> Fields1 = []
        ;   arg(1, From, Separator), split_string(After, Separator, "", [""|Pieces]), Pieces = [_|_],
            fields(Pieces, Texts1, [], From, Fields1)
        )
    ).

/* What is not in quotes may have to lose the blanks at its ends. */
plain(Before, Piece, From, Field) :-
    joined(Before, Piece, Text0), arg(2, From, Blanks), arg(3, From, Values),
    ( Blanks == "" -> Text = Text0 ; split_string(Text0, "", Blanks, [Text]) ),
    value(Values, Text, Field).
joined(Before, Last, Text) :-
    ( Before == [] -> Text = Last ; reverse([Last|Before], Parts), atomics_to_string(Parts, Text) ).

/* ----- Writing ----- */

csv_write_file(File, Rows) :- csv_write_file(File, Rows, []).
csv_write_file(File, Rows, Options) :-
    must_be(list, Rows), file_options(File, Options, How),
    setup_call_cleanup(open(File, write, Out, Options), lines(Rows, How, Out), close(Out)).

csv_write_stream(Stream, Rows, Options) :-
    must_be(list, Rows), csv_options(How, Options), lines(Rows, How, Stream).

lines([], _, _).
lines([Row|Rows], How, Out) :-
    line(Row, How, Line), format(Out, '~w\r\n', [Line]), lines(Rows, How, Out).

/* line(+Row, +How, -Line): the fields are joined, and looked at one by one only if the line has more
 * special characters than the separators between them. */
line(Row, How, Line) :-
    Row =.. [_|Fields], arg(1, How, Separator), arg(9, How, Special),
    (   Fields == [] -> Line = ""
    ;   catch(atomic_list_concat(Fields, Separator, Line0), error(_, _), fail),
        split_string(Line0, Special, "", Pieces), length(Pieces, N), length(Fields, N)
    ->  Line = Line0
    ;   field_texts(Fields, Special, Texts), atomic_list_concat(Texts, Separator, Line)
    ).

field_texts([], _, []).
field_texts([Field|Fields], Special, [Text|Texts]) :-
    (   ( var(Field) ; Field == [] ) -> Text = "[]"
    ;   number(Field) -> Text = Field
    ;   atomic(Field)
    ->  (   split_string(Field, Special, "", [_]) -> Text = Field
        ;   split_string(Field, "\"", "", Pieces), atomic_list_concat(Pieces, "\"\"", Text0),
            atomic_list_concat(["\"", Text0, "\""], Text)
        )
    ;   number_codes(Field, _)
    ),
    field_texts(Fields, Special, Texts).
