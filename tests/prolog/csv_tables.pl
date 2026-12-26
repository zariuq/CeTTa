:- use_module(laws).
:- use_module(library(csv)).
:- use_module(library(pure_input)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Tables in text, with a record on each line and a separator between the fields. */

/* read(+Text, +Options, -Rows) */
read(Text, Options, Rows) :-
    string_codes(Text, Codes),
    ( catch(phrase(csv(Rows0, Options), Codes), error(E, _), Rows0 = E) -> Rows = Rows0 ; Rows = no ).
written(Rows, Options, Text) :-
    ( catch(phrase(csv(Rows, Options), Codes), error(E, _), true) -> true ; E = no ),
    ( var(E) -> string_codes(Text, Codes) ; Text = E ).

/* in_file(+Text, +Extension, -File, :Goal): the goal has the text in a file, which is deleted. */
:- meta_predicate in_file(+, +, -, 0).
in_file(Text, Extension, File, Goal) :-
    tmp_file(table, Base), file_name_extension(Base, Extension, File),
    setup_call_cleanup(open(File, write, Out, [encoding(utf8)]), write(Out, Text), close(Out)),
    call_cleanup(once(Goal), delete_file(File)).
result(Goal, Result, Shown) :-
    ( catch(Goal, error(E, _), true) -> ( var(E) -> Shown = Result ; Shown = E ) ; Shown = no ).
text_of(File, Text) :-
    setup_call_cleanup(open(File, read, In, [encoding(utf8), newline(posix)]),
        read_string(In, _, Text), close(In)).

/* A line ends in a newline, a return or both, and the last one may have no end. */
law(( member(T, ["", "\n", "a", "a\n", "a,b\nc,d", "a,b\r\nc,d\r\n", "a,b\rc,d\r", "a\n\nb\n", ",",
     ",\n", "a,", ",,a", " a , b "]), read(T, [], R) ), T-R,
    [""-[], "\n"-[row('')], "a"-[row(a)], "a\n"-[row(a)], "a,b\nc,d"-[row(a, b), row(c, d)],
     "a,b\r\nc,d\r\n"-[row(a, b), row(c, d)], "a,b\rc,d\r"-[row(a, b), row(c, d)],
     "a\n\nb\n"-[row(a), row(''), row(b)], ","-[row('', '')], ",\n"-[row('', '')], "a,"-[row(a, '')],
     ",,a"-[row('', '', a)], " a , b "-[row(' a ', ' b ')]]).
/* In quotes a field may have separators, ends of lines, and quotes that are doubled. */
law(( member(T, ["\"a\"", "\"a,b\",c", "\"a\"\"b\"", "\"\"", "\"\"\"\"", "\"\",\"\"\n",
     "\"a\nb\",c\nd,e", "\"a\r\nb\"", "\"a\n\n\nb\"\n", "x,\"\"\"a\"\",\"\"b\"\"\"\ny,z"]),
     read(T, [], R) ), T-R,
    ["\"a\""-[row(a)], "\"a,b\",c"-[row('a,b', c)], "\"a\"\"b\""-[row('a"b')], "\"\""-[row('')],
     "\"\"\"\""-[row('"')], "\"\",\"\"\n"-[row('', '')], "\"a\nb\",c\nd,e"-[row('a\nb', c), row(d, e)],
     "\"a\r\nb\""-[row('a\r\nb')], "\"a\n\n\nb\"\n"-[row('a\n\n\nb')],
     "x,\"\"\"a\"\",\"\"b\"\"\"\ny,z"-[row(x, '"a","b"'), row(y, z)]]).
/* Elsewhere than at the beginning of a field a quote is a character like the others. */
law(( member(T, ["a\"b", "a\"b\",c", " \"a\"", "a,b\"\nc,d"]), read(T, [], R) ), T-R,
    ["a\"b"-[row('a"b')], "a\"b\",c"-[row('a"b"', c)], " \"a\""-[row(' "a"')],
     "a,b\"\nc,d"-[row(a, 'b"'), row(c, d)]]).
law(( member(T, ["\"a", "a,\"b\nc,d\n", "\"a\"b", "\"a\" ,b", "\"a\" "]), read(T, [], R) ), T-R,
    ["\"a"-no, "a,\"b\nc,d\n"-no, "\"a\"b"-no, "\"a\" ,b"-no, "\"a\" "-no]).
/* A field that reads as a number is one, in quotes too. */
law(( member(T, ["1", "-1.5", "+1", "1e3", "0x1F", "1r3", "1_000", "\"12\"", "- 1", " 1", "1 ", "1.",
     ".5", "0123", "1.0Inf", "inf", "12:30", "2020-01-01", "[]", "true", "A"]),
     read(T, [], [row(X)]) ), X,
    [1, -1.5, 1, 1000.0, 31, 1r3, 1000, 12, '- 1', ' 1', '1 ', '1.', '.5', 123, 1.0Inf, inf, '12:30',
     '2020-01-01', '[]', true, 'A']).
law(( member(T-Os, ["1,a,1.5"-[convert(false)], "Ab,1e2,\"\u00c4B\""-[case(down)],
     "Ab,1e2,\u00e4b"-[case(up)], "Ab,1e2"-[case(up), convert(false)], "Ab"-[case(preserve)]]),
     read(T, Os, R) ), R,
    [[row('1', a, '1.5')], [row(ab, 100.0, äb)], [row('AB', 100.0, 'ÄB')], [row('AB', '1E2')],
     [row('Ab')]]).

/* The other options. */
law(( member(T-Os, ["a;b\n\"c;d\";e,f"-[separator(0';)], "a\tb,c"-[separator(0'\t)],
     "\"a\",b\"c\nd,\"e"-[ignore_quotes(true)], " a ,\tb c\t, \" d \" ,\" e \""-[strip(true)],
     "a,b"-[functor(f)], "a,b"-[functor(f), functor(g)], "a,b"-[other(1)]]), read(T, Os, R) ), R,
    [[row(a, b), row('c;d', 'e,f')], [row(a, 'b,c')], [row('"a"', 'b"c'), row(d, '"e')],
     [row(a, 'b c', '" d "', ' e ')], [f(a, b)], [g(a, b)], [row(a, b)]]).
law(( member(T, ["#x\n# y\n\n\r\na\n#z", "#x\na", "\n\na", "#x", "", "a\n#x", "\n#x\na"]),
     read(T, [skip_header('#')], R) ), T-R,
    ["#x\n# y\n\n\r\na\n#z"-[row(a), row('#z')], "#x\na"-[row(a)], "\n\na"-[row(a)], "#x"-[], ""-[],
     "a\n#x"-[row(a), row('#x')], "\n#x\na"-[row('#x'), row(a)]]).
law(( member(T-Os, ["a,b\nc"-[], "a\nb,c"-[], "a,b\n\nc,d"-[], "a,b"-[arity(2)], "a,b"-[arity(3)],
     "a,b\nc"-[match_arity(false)], "a,b\nc\n\n"-[match_arity(false), arity(1)]]),
     read(T, Os, R) ), T-R,
    ["a,b\nc"-domain_error(row_arity(2), 1), "a\nb,c"-domain_error(row_arity(1), 2),
     "a,b\n\nc,d"-domain_error(row_arity(2), 1), "a,b"-[row(a, b)], "a,b"-domain_error(row_arity(3), 2),
     "a,b\nc"-[row(a, b), row(c)], "a,b\nc\n\n"-[row(a, b), row(c), row('')]]).
law(( member(O, [separator(x), separator(_), strip(1), ignore_quotes(x), convert(x), case(x),
     functor("f"), functor(_), arity(a), arity(_), match_arity(x), skip_header("#")]),
     read("a", [O], R) ), O-R,
    [separator(x)-type_error(integer, x), separator(_)-instantiation_error,
     strip(1)-type_error(boolean, 1), ignore_quotes(x)-type_error(boolean, x),
     convert(x)-type_error(boolean, x), case(x)-type_error(oneof([down, preserve, up]), x),
     functor("f")-type_error(atom, "f"), functor(_)-instantiation_error,
     arity(a)-type_error(integer, a), arity(_)-instantiation_error,
     match_arity(x)-type_error(boolean, x), skip_header("#")-type_error(atom, "#")]).

/* Writing. A field stands in quotes if it has a separator, a quote or an end of a line. */
law(( member(Rs, [[], [row(a, b), row(c)], [row('')], [row('', '')], [f(1, -1.5, 1r3)],
     [row('a,b', 'c"d', '"', 'e\nf', 'g\rh', ' i ', 'j;k')], [row("s", "t,u", '1', [], {})], [row],
     [a]]), written(Rs, [], T) ), T,
    ["", "a,b\r\nc\r\n", "\r\n", ",\r\n", "1,-1.5,1r3\r\n",
     "\"a,b\",\"c\"\"d\",\"\"\"\",\"e\nf\",\"g\rh\", i ,j;k\r\n", "s,\"t,u\",1,[],{}\r\n", "\r\n",
     "\r\n"]).
law(( member(Rs-Os, [[row(a, 'b;c', 'd,e')]-[separator(0';)], [row('a\tb', 'c,d')]-[separator(0'\t)],
     [f(a), g(b, c)]-[functor(h), arity(3)]]), written(Rs, Os, T) ), T,
    ["a;\"b;c\";d,e\r\n", "\"a\tb\"\tc,d\r\n", "a\r\nb,c\r\n"]).
law(( member(Rs, [[row(f(x))], [row(a, [b])], [[a, b]]]), written(Rs, [], T) ), T,
    [type_error(number, f(x)), type_error(number, [b]), type_error(number, [b])]).
law(( phrase(("x", csv([row(a)]), "y"), Cs), atom_codes(A, Cs) ), A, ['xa\r\ny']).
law(( phrase(csv([row(a)]), `a\r\nx`, Rest) ), Rest, [[120]]).
/* Rows with variables are read, ground ones are compared with the text as it would be written. */
law(( member(Rs-T, [[row(a, _)]-"a,b\n", [_|_]-"a\nb", [_]-"a\nb", [row(b, _)]-"a,b",
     [row(a, b)]-"a,b\r\n", [row(a, b)]-"a,b\n", []-"", []-"a"]), string_codes(T, Cs),
     ( phrase(csv(Rs), Cs) -> R = Rs ; R = no ) ), T-R,
    ["a,b\n"-[row(a, b)], "a\nb"-[row(a), row(b)], "a\nb"-no, "a,b"-no, "a,b\r\n"-[row(a, b)],
     "a,b\n"-no, ""-[], "a"-no]).
/* What is written reads back, but for numbers in atoms. */
law(( Rs = [row(a, 'b,c', 1), row('"', '\n', -2.5), row('', ' x ', 'y"z"')], phrase(csv(Rs), Cs),
     phrase(csv(Rs1), Cs), ( Rs1 == Rs -> R = same ; R = Rs1 ) ), R, [same]).

/* Reading takes the text to its end. */
law(( member(G-R, [phrase((csv(R), "x"), `a,bx`)-R, phrase(("x,", csv(R)), `x,a,b\n`)-R,
     phrase(csv(R), `a,b`, `b`)-R, phrase(csv(R), [0'a|b])-R]), ( G -> S = R ; S = no ) ), S,
    [no, [row(a, b)], no, no]).

/* Files. The separator is a tab if the name ends in .tsv. */
law(( member(E, [csv, tsv, 'TSV', txt]), in_file("a\tb,c\n1\t2,3\n", E, F, csv_read_file(F, R)) ), E-R,
    [csv-[row('a\tb', c), row('1\t2', 3)], tsv-[row(a, 'b,c'), row(1, '2,3')],
     'TSV'-[row(a, 'b,c'), row(1, '2,3')], txt-[row('a\tb', c), row('1\t2', 3)]]).
law(( in_file("a\tb,c\n1\t2,3\n", tsv, F, csv_read_file(F, R, [separator(0',), functor(f)])) ), R,
    [[f('a\tb', c), f('1\t2', 3)]]).
law(( member(T, ["a,b\n1,\"x\r\ny\"\n", "", "a,b\nc", "a,\"b", "\u00e9,\u20ac\n"]),
     in_file(T, csv, F, result(csv_read_file(F, R, [encoding(utf8)]), R, S)) ), S,
    [[row(a, b), row(1, 'x\r\ny')], [], domain_error(row_arity(2), 1), no, [row(é, €)]]).
law(( member(F, [_, 'no/such/file.csv']), result(csv_read_file(F, R), R, S) ), S,
    [instantiation_error, existence_error(source_sink, 'no/such/file.csv')]).
law(( member(T, ["a,b\n1,\"x\r\ny\"\n\nlast", "a,b\n\"c\"d\ne,f\n", ""]), in_file(T, csv, F,
     findall(N-R, csv_read_file_row(F, R, [line(N), encoding(utf8)]), L)) ), L,
    [[1-row(a, b), 2-row(1, 'x\ny'), 3-row(''), 4-row(last)], [1-row(a, b)], []]).
law(( in_file("a,b\n1,2\n3,4\n", csv, F, findall(X, csv_read_file_row(F, row(_, X), []), L)) ), L,
    [[b, 2, 4]]).
law(( in_file("a,b\nc\n", csv, F, ( result(findall(R, csv_read_file_row(F, R, [arity(2)]), L), L, S),
     csv_read_file_row(F, R1, []) )) ), S-R1, [domain_error(row_arity(2), 1)-row(a, b)]).
law(( member(E-Os, [csv-[], tsv-[], tsv-[separator(0';)], csv-[encoding(utf8)]]), in_file("", E, F,
     ( csv_write_file(F, [row(a, 'b,c'), row('d\te', '\u00e9')], [encoding(utf8)|Os]),
     text_of(F, T) )) ), T,
    ["a,\"b,c\"\r\nd\te,é\r\n", "a\tb,c\r\n\"d\te\"\té\r\n", "a;b,c\r\nd\te;é\r\n",
     "a,\"b,c\"\r\nd\te,é\r\n"]).
law(( in_file("", csv, F, ( result(csv_write_file(F, [row(a), row(f(x))]), x, S),
     text_of(F, T) )) ), S-T, [type_error(number, f(x))-"a\r\n"]).
law(( member(Rs, [foo, [row(a)|_], _]), result(csv_write_stream(user_output, Rs, []), x, S) ), S,
    [type_error(list, foo), instantiation_error, instantiation_error]).
law(( with_output_to(string(T), ( current_output(O), csv_write_stream(O, [row(a, b)], []),
     csv_write_stream(O, [row(_, 'c,d')], [separator(0';)]) )) ), T, ["a,b\r\n[];c,d\r\n"]).

/* One record after the other from a stream. */
law(( open_string("a,b\r\n1,\"x\r\ny\"\r\nc,d", S), csv_options(C, []), csv_read_row(S, A, C),
     csv_read_row(S, B, C), csv_read_row(S, D, C), csv_read_row(S, E, C), csv_read_row(S, E1, C),
     close(S) ), [A, B, D, E, E1], [[row(a, b), row(1, 'x\ny'), row(c, d), end_of_file, end_of_file]]).
/* The first one says how many fields there are. */
law(( member(Os, [[], [match_arity(false)], [arity(1)]]), open_string("a,b\nc\n", S),
     csv_options(C, Os), result(( csv_read_row(S, A, C), csv_read_row(S, B, C) ), A-B, R),
     close(S) ), R, [domain_error(row_arity(2), 1), row(a, b)-row(c), domain_error(row_arity(1), 2)]).
law(( open_string("a,b\nc,d\n", S), csv_options(C, []),
     ( csv_read_row(S, row(c, _), C) -> A = yes ; A = no ), read_string(S, _, Rest), close(S) ), A-Rest,
    [no-"c,d\n"]).
law(( open_string("title\n1;2\n3;4", S), get_char(S, C), read_string(S, "\n", "", _, _),
     csv_read_stream(S, R, [separator(0';), functor(f)]), ( at_end_of_stream(S) -> E = yes ; E = no ),
     close(S) ), C-R-E, [t-[f(1, 2), f(3, 4)]-yes]).

/* A file as a list that is read as it is needed. */
heading(Heading, Rows) --> to_newline(Codes), { atom_codes(Heading, Codes) }, csv(Rows).
to_newline([]) --> "\n", !.
to_newline([C|Cs]) --> [C], to_newline(Cs).
table_or_length(Rows) --> csv(Rows).
table_or_length(Length, Codes, []) :- length(Codes, Length).
law(( findall(L, ( between(1, 1500, I), format(string(L), "~w,\"a ~w\"~n", [I, I]) ), Ls),
     atomics_to_string(["Heading, 1\n"|Ls], T), in_file(T, csv, F, phrase_from_file(heading(H, Rs), F)),
     length(Rs, N), last(Rs, R) ), H-N-R, ['Heading, 1'-1500-row(1500, 'a 1500')]).
/* A grammar that looks at the list again after csv//1 finds it unchanged. */
law(( member(End, ["", "x,\"open"]), findall(L, ( between(1, 1500, I),
     format(string(L), "~w,\"a ~w\"~n", [I, I]) ), Ls), append(Ls, [End], Ls1),
     atomics_to_string(Ls1, T), in_file(T, csv, F, findall(R,
     ( phrase_from_file(table_or_length(R0), F), ( is_list(R0) -> length(R0, R) ; R = R0 ) ),
     Rs)) ), Rs, [[1500, 18786], [18793]]).

law(( numlist(1, 20000, L), findall(row(I, 'a b', "c,d"), member(I, L), Rs), phrase(csv(Rs), Cs),
     phrase(csv(Rs1), Cs), length(Rs1, N), last(Rs1, R) ), N-R, [20000-row(20000, 'a b', 'c,d')]).
law(( length(L, 5000), maplist(=('x,"y'), L), Row =.. [row|L], phrase(csv([Row]), Cs),
     phrase(csv([Row1]), Cs), ( Row1 == Row -> R = same ; R = other ) ), R, [same]).
law(( member(G, [phrase(csv(_), `a,b\n"c",d`), phrase(csv(_), `a\nb`), phrase(csv([row(a)]), _),
     csv_options(_, []), with_output_to(string(_),
     ( current_output(O), csv_write_stream(O, [row(a)], []) ))]), call_cleanup(G, D = yes),
     D == yes ), x, [x, x, x, x, x]).

:- initialization(( check_laws(csv_tables), halt )).
