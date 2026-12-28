/* JSON texts: reading and writing them. An object is a term json([Name=Value, ...]) for the older
 * predicates and a dict for those with dict in their names; the writers take both. */
:- module(json, [
    json_read/2, json_read/3, json_read_dict/2, json_read_dict/3, atom_json_term/3, atom_json_dict/3,
    json_write/2, json_write/3, json_write_dict/2, json_write_dict/3, is_json_term/1, is_json_term/2,
    json/4]).
:- use_module(library(quasi_quotations)).
:- quasi_quotation_syntax(json).
:- autoload(library(lists), [reverse/2]).
:- autoload(library(option), [select_option/4]).

/* json_write_hook(+Term, +Stream, +State, +Options) writes a term in its own way.
 * json_dict_pairs(+Dict, -Pairs) orders the keys of an object. */
:- multifile json_write_hook/4, json_dict_pairs/2.

/* Options are checked, all of them, before anything is read or written. Of an option that is given
 * twice the last one counts. What an option list has besides these is for somebody else. */
option_type(null, ground).
option_type(true, ground).
option_type(false, ground).
option_type(end_of_file, ground).
option_type(value_string_as, oneof([atom, string])).
option_type(tag, atom).
option_type(default_tag, (var ; atom)).
option_type(non_finite, oneof([error, null, json5])).

layout_type(indent, nonneg).
layout_type(step, positive_integer).
layout_type(tab, positive_integer).
layout_type(width, nonneg).
layout_type(serialize_unknown, boolean).

/* checked(+Options, :Types, +Known, -Values): Known is a list of Name-Default, Values has the values
 * in the same order. */
checked(Options, Types, Known, Values) :- given(Options, Types, Given), chosen(Known, Given, Values).

given(Options, _, []) :- var(Options), !.
given([], _, []).
given([Option|Options], Types, Given) :-
    (   compound(Option), compound_name_arguments(Option, Name, [Value]), call(Types, Name, Type)
    ->  must_have(Type, Value), Given = [Name-Value|Rest]
    ;   var(Option) -> throw(error(instantiation_error, _))
    ;   Given = Rest
    ),
    given(Options, Types, Rest).

must_have(Type, Value) :- of_type(Type, Value), !.
must_have(Type, Value) :- ( var(Value) ; Type == ground ), !, throw(error(instantiation_error, _)).
must_have(Type, Value) :- throw(error(type_error(Type, Value), _)).

of_type(ground, V) :- ground(V).
of_type(atom, V) :- atom(V).
of_type((var ; atom), V) :- ( var(V) ; atom(V) ).
of_type(oneof(Vs), V) :- atom(V), memberchk(V, Vs).
of_type(positive_integer, V) :- integer(V), V > 0.
of_type(nonneg, V) :- integer(V), V >= 0.
of_type(boolean, V) :- ( V == true ; V == false ).

chosen([], _, []).
chosen([Name-Default|Known], Given, [Value|Values]) :-
    ( last_of(Given, Name, none, some(Value0)) -> Value = Value0 ; Value = Default ),
    chosen(Known, Given, Values).

last_of([], _, Last, Last).
last_of([Name-Value|Given], Key, Last0, Last) :-
    ( Name == Key -> last_of(Given, Key, some(Value), Last) ; last_of(Given, Key, Last0, Last) ).

/* What stands for null, true and false, and the kind of the texts, for terms and for dicts. */
kind(term, [null- @(null), true- @(true), false- @(false), value_string_as-atom]).
kind(dict, [null-null, true-true, false-false, value_string_as-string]).

/* Reading. The options go with in/9: null, true and false, the kind of a text, whether numbers may be
 * infinite, term or dict, whether the stream knows its place, whether it can go back to one,
 * and which variables a quotation can use.
 * Nothing behind the value is taken from the stream. */
json_read(Stream, Term) :- json_read(Stream, Term, []).
json_read(Stream, Term, Options) :- read_as(term, Stream, Term, Options).
json_read_dict(Stream, Dict) :- json_read_dict(Stream, Dict, []).
json_read_dict(Stream, Dict, Options) :- read_as(dict, Stream, Dict, Options).

% Only a variable explicitly listed as a syntax argument may occur as
% a value. Keep the enclosing sentence's variable identities and order.
json(Content, Args, Names, Value) :-
    quasi_quotations:'$quotation_names'(Names,Args,Visible),
    with_quasi_quotation_input(Content,Stream,read_as(dict,Stream,Value,[],quoted(Visible))).

read_as(Kind, Stream, Term, Options) :- read_as(Kind, Stream, Term, Options, plain).
read_as(Kind, Stream, Term, Options, Variables) :-
    kind(Kind, Constants),
    '$append'(Constants, [end_of_file-error, non_finite-error, tag-'', default_tag-(#)], Known),
    checked(Options, option_type, Known, [Null, True, False, Text, End, Finite, Tag, Default]),
    ( nonvar(Stream) -> true ; throw(error(instantiation_error, context(system:get_code/2, _))) ),
    ( stream_property(Stream, position(_)) -> Placed = true ; Placed = false ),
    ( Placed == true, stream_property(Stream, reposition(true)) -> Returns = true ; Returns = false ),
    next(Stream, illegal_json, C),
    (   C =:= -1
    ->  ( End == error -> wrong(Stream, unexpected_end_of_file) ; Term = End )
    ;   In = in(Null, True, False, Text, Finite, Kind, Placed, Returns, Variables),
        value(C, Stream, In, Term0, Objects, []), reverse(Objects, OuterFirst),
        catch(dicts(OuterFirst, Tag, Default), error(duplicate_key(_), _),
            dicts(Objects, Tag, Default)),
        Term = Term0
    ).

/* next(+Stream, +What, -Code): the next code that is no white space. What is wrong if it is a code that
 * no text has here: the indentation of a line is read in one step, up to a sign that may follow. */
next(Stream, What, C) :- get_code(Stream, C0), next(C0, Stream, What, C).
next(C0, Stream, What, C) :-
    (   C0 =:= 0'\n
    ->  signs(Signs), read_string(Stream, Signs, "", C, Text),
        ( split_string(Text, "", " \t\r\n", [""]) -> true ; strange(Text, C, Stream, What) )
    ;   ( C0 =:= 0'\s ; C0 =:= 0'\r ; C0 =:= 0'\t ) -> next(Stream, What, C)
    ;   C = C0
    ).

/* The signs of ASCII, and those that neither are in a number nor separate numbers. */
signs("!\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~").
other_signs("!\"#$%&'()*/:;<=>?@ABCDFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdfghijklmnopqrstuvwxyz{|}~").

/* The first code that is no white space is the wrong one. */
strange(Text, End, Stream, What) :-
    string_codes(Text, Codes), '$append'(Before, [C|Behind0], Codes), \+ memberchk(C, ` \t\r\n`), !,
    column(Before, 0, Column0), Column is Column0+1, behind(End, Behind0, Behind),
    syntax_error(Stream, json(What), Column, Behind).

column([], Column, Column).
column([C|Cs], Column0, Column) :-
    (   ( C =:= 0'\n ; C =:= 0'\r ) -> Column1 = 0
    ;   C =:= 0'\t -> Column1 is (Column0 \/ 7)+1
    ;   Column1 is Column0+1
    ),
    column(Cs, Column1, Column).

behind(-1, Behind, Behind) :- !.
behind(End, Behind, [End|Behind]).

/* value(+Code, +Stream, +In, -Value, -Objects, ?Rest): the first code has been read already. Objects
 * are those that become dicts when the whole text has been read, the inner ones first. They are made
 * from the outer ones on, as making a dict takes time for all that its values hold already; the order
 * of the text tells which of two repeated names is the error. */
value(0'", Stream, In, Value, Os, Os) :- !,
    text(Stream, Text), arg(4, In, Type), as_type(Type, Text, Value).
value(0'{, Stream, In, Value, Os0, Os) :- !,
    next(Stream, illegal_json, C), members(C, Stream, In, Members, Os0, Os1),
    ( arg(6, In, dict) -> Os1 = [Members-Value|Os] ; Os1 = Os, Value = json(Members) ).
value(0'[, Stream, In, Values, Os0, Os) :- !,
    next(Stream, illegal_json, C),
    ( C =:= 0'] -> Values = [], Os0 = Os ; elements(C, Stream, In, Values, Os0, Os) ).
value(0't, Stream, In, Value, Os, Os) :- !, rest(`rue`, Stream, true), arg(2, In, Value).
value(0'f, Stream, In, Value, Os, Os) :- !, rest(`alse`, Stream, false), arg(3, In, Value).
value(0'n, Stream, In, Value, Os, Os) :- !, rest(`ull`, Stream, null), arg(1, In, Value).
value(0'N, Stream, In, Value, Os, Os) :- arg(5, In, json5), !,
    rest(`aN`, Stream, 'NaN'), Value is nan.
value(0'I, Stream, In, Value, Os, Os) :- arg(5, In, json5), !,
    rest(`nfinity`, Stream, 'Infinity'), Value is inf.
value(C, Stream, In, Value, Os, Os) :- begins_number(C), !, last_number(C, Stream, In, Value).
value(C, Stream, In, Value, Os, Os) :-
    arg(9,In,quoted(Names)),code_type(C,prolog_var_start),!,
    name_suffix(Stream,Codes),atom_codes(Name,[C|Codes]),
    ( memberchk(Name=Value,Names) -> true ; wrong(Stream,non_existing_var(Name,Names)) ).
value(_, Stream, _, _, _, _) :- wrong(Stream, illegal_json).

name_suffix(Stream,Codes) :-
    peek_code(Stream,C),
    ( C >= 0,code_type(C,prolog_identifier_continue) ->
        get_code(Stream,C),Codes=[C|Rest],name_suffix(Stream,Rest)
    ; Codes=[] ).

rest([], _, _).
rest([C|Cs], Stream, Word) :-
    get_code(Stream, C0), ( C0 =:= C -> rest(Cs, Stream, Word) ; wrong(Stream, json_expected(Word)) ).

/* A value inside an array or an object, and the next code behind it. */
value(C, Stream, In, What, Value, Os0, Os, Next) :-
    (   begins_number(C) -> Os0 = Os, number(C, Stream, In, What, Value, Next)
    ;   value(C, Stream, In, Value, Os0, Os), next(Stream, What, Next)
    ).

elements(C, Stream, In, Values, Os0, Os) :-
    (   begins_number(C), arg(8, In, true)
    ->  (   numbers(C, Stream, Values, Rest, Next)
        ->  (   Next =:= 0'] -> Rest = [], Os0 = Os
            ;   Values = [_|Others], Others == Rest -> singly(Next, Stream, In, Rest, Os0, Os)
            ;   elements(Next, Stream, In, Rest, Os0, Os)
            )
        ;   singly(C, Stream, In, Values, Os0, Os)
        )
    ;   elements(elements, C, Stream, In, Values, Os0, Os)
    ).
singly(C, Stream, In, Values, Os0, Os) :- elements(singly, C, Stream, In, Values, Os0, Os).

/* One element, and the others by the predicate Others. */
elements(Others, C, Stream, In, [Value|Values], Os0, Os) :-
    value(C, Stream, In, illegal_array, Value, Os0, Os1, C1),
    (   C1 =:= 0',
    ->  next(Stream, illegal_json, C2),
        ( C2 =:= 0'] -> Values = [], Os1 = Os ; call(Others, C2, Stream, In, Values, Os1, Os) )
    ;   C1 =:= 0'] -> Values = [], Os1 = Os
    ;   wrong(Stream, illegal_array)
    ).

/* Numbers in a row are read in one step, as a list of Prolog. If something else is among them the
 * stream goes back, and they are read singly, which finds the place of an error. Next is the first
 * code behind the row, a bracket or the beginning of another value. */
numbers(C, Stream, Values, Rest, Next) :-
    stream_property(Stream, position(Place)),
    other_signs(Signs), read_string(Stream, Signs, "", Next, Part),
    ( row(Next, C, Part, Values, Rest) -> true ; set_stream_position(Stream, Place), fail ).

row(Next, C, Part, Values, Rest) :-
    Next =\= -1, char_code(Char, C), string_concat(Char, Part, Text),
    split_string(Text, ",", " \t\r\n", Fields), atomics_to_string(Fields, ",", Text1),
    ( string_concat(Text2, ",", Text1) -> true ; Next =:= 0'], Text2 = Text1 ),
    split_string(Text2, " \t\r\n", "0123456789.-+eE,", [""]),
    atomics_to_string(["[", Text2, "]"], List),
    catch(term_string(Numbers, List), error(syntax_error(_), _), fail),
    \+ ( '$member'(Number, Numbers), \+ number(Number) ),
    ( Next =:= 0'] -> Values = Numbers ; '$append'(Numbers, Rest, Values) ).

members(0'}, _, _, [], Os, Os) :- !.
members(0'", Stream, In, [Name=Value|Members], Os0, Os) :- !,
    text(Stream, Text), atom_string(Name, Text),
    next(Stream, illegal_json, C1), ( C1 =:= 0': -> true ; wrong(Stream, illegal_json) ),
    next(Stream, illegal_json, C2), ( C2 =:= -1 -> wrong(Stream, unexpected_end_of_file) ; true ),
    value(C2, Stream, In, illegal_object, Value, Os0, Os1, C3),
    (   C3 =:= 0', -> next(Stream, illegal_json, C4), members(C4, Stream, In, Members, Os1, Os)
    ;   C3 =:= 0'} -> Members = [], Os1 = Os
    ;   wrong(Stream, illegal_object)
    ).
members(_, Stream, _, _, _, _) :- wrong(Stream, illegal_json).

/* The value of the key Key is the tag if it is a text. */
dicts([], _, _).
dicts([Members-Dict|Objects], Key, Default) :-
    (   Key \== '', taken(Members, Key, Text, Others), ( atom(Text) ; string(Text) )
    ->  atom_string(Tag, Text)
    ;   copy_term(Default, Tag), Others = Members
    ),
    dict_create(Dict, Tag, Others), dicts(Objects, Key, Default).

taken([Name=Value|Members], Key, Text, Others) :-
    (   Name == Key -> Text = Value, Others = Members
    ;   Others = [Name=Value|Rest], taken(Members, Key, Text, Rest)
    ).

as_type(string, Text, Text).
as_type(atom, Text, Atom) :- atom_string(Atom, Text).

/* The text after a quote. Most have no escapes and are read in one step. */
text(Stream, Text) :-
    read_string(Stream, "\"\\", "", End, Part),
    (   End =:= 0'" -> Text = Part
    ;   parts(End, Stream, Parts), atomics_to_string([Part|Parts], Text)
    ).

parts(0'", _, []) :- !.
parts(0'\\, Stream, [Char, Part|Parts]) :- !,
    get_code(Stream, C), escaped(C, Stream, Char),
    read_string(Stream, "\"\\", "", End, Part), parts(End, Stream, Parts).
parts(_, Stream, _) :- wrong(Stream, eof_in_string).

escaped(0'u, Stream, Char) :- !,
    hexadecimal(Stream, Code),
    (   Code >= 0xD800, Code < 0xDC00
    ->  half(0'\\, Stream), half(0'u, Stream), hexadecimal(Stream, Low),
        ( Low >= 0xDC00, Low < 0xE000 -> true ; wrong(Stream, illegal_surrogate_pair) ),
        C is 0x10000 + (Code-0xD800)*0x400 + Low-0xDC00
    ;   Code >= 0xDC00, Code < 0xE000 -> wrong(Stream, illegal_surrogate_pair)
    ;   C = Code
    ),
    char_code(Char, C).
escaped(C, _, Char) :- escape(C, Code), !, char_code(Char, Code).
escaped(_, Stream, _) :- wrong(Stream, illegal_string_escape).

half(C, Stream) :- get_code(Stream, C0), ( C0 =:= C -> true ; wrong(Stream, illegal_surrogate_pair) ).

hexadecimal(Stream, Code) :-
    digit(Stream, A), digit(Stream, B), digit(Stream, C), digit(Stream, D),
    Code is ((A*16+B)*16+C)*16+D.
digit(Stream, D) :-
    get_code(Stream, C),
    (   C >= 0'0, C =< 0'9 -> D is C-0'0
    ;   C >= 0'a, C =< 0'f -> D is C-0'a+10
    ;   C >= 0'A, C =< 0'F -> D is C-0'A+10
    ;   wrong(Stream, hexdigit_expected)
    ).

escape(0'", 0'").
escape(0'\\, 0'\\).
escape(0'/, 0'/).
escape(0'b, 0'\b).
escape(0'f, 0'\f).
escape(0'n, 0'\n).
escape(0'r, 0'\r).
escape(0't, 0'\t).

/* All signs that can be in a number belong to it. What they are is decided afterwards. */
begins_number(C) :- C =< 0'9, ( C >= 0'0 -> true ; C =:= 0'- ).

is_number(Codes, Number) :-
    catch(number_codes(Number0, Codes), error(syntax_error(_), _), fail), !, Number = Number0.
is_number(Codes, Number) :- atom_codes(Text, Codes), term_to_atom(Number, Text), number(Number).

/* A number that is the whole text: nothing behind it may be read. */
last_number(C, Stream, In, Number) :-
    peek_code(Stream, C1),
    (   C =:= 0'-, C1 =:= 0'I, arg(5, In, json5) -> get_code(Stream, _), minus_infinity(Stream, Number)
    ;   signs(C1, Stream, Cs),
        ( is_number([C|Cs], Number) -> true ; syntax_error(Stream, illegal_number) )
    ).

signs(C, Stream, Cs) :-
    (   sign(C) -> get_code(Stream, _), Cs = [C|Rest], peek_code(Stream, C1), signs(C1, Stream, Rest)
    ;   Cs = []
    ).
sign(C) :- memberchk(C, `0123456789.-+eE`).

minus_infinity(Stream, Number) :- rest(`nfinity`, Stream, 'Infinity'), Number is -inf.

/* Any other number is read in one step with the code behind it. */
number(C, Stream, In, What, Number, Next) :-
    ( arg(7, In, true) -> line_position(Stream, Column) ; true ),
    no_signs_of_numbers(Signs), read_string(Stream, Signs, "", End, Text), string_codes(Text, Cs),
    (   Cs == [], C =:= 0'-, End =:= 0'I, arg(5, In, json5)
    ->  minus_infinity(Stream, Number), next(Stream, What, Next)
    ;   split_string(Text, "", "0123456789.-+eE", [""]), is_number([C|Cs], Number)
    ->  next(End, Stream, What, Next)
    ;   no_number([C|Cs], End, Stream, What, Column)
    ).

no_signs_of_numbers(
    " \t\r\n!\"#$%&'()*,/:;<=>?@ABCDFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdfghijklmnopqrstuvwxyz{|}~").

no_number(Codes, End, Stream, What, Column0) :-
    leading_signs(Codes, Signs, Others), length(Signs, N),
    ( integer(Column0) -> Column is Column0+N-1 ; true ),
    (   Others = [_|Behind0], is_number(Signs, _)
    ->  ( integer(Column) -> Column1 is Column+1 ; true ), behind(End, Behind0, Behind),
        syntax_error(Stream, json(What), Column1, Behind)
    ;   behind(End, Others, Behind), syntax_error(Stream, illegal_number, Column, Behind)
    ).

leading_signs([C|Cs], [C|Signs], Others) :- sign(C), !, leading_signs(Cs, Signs, Others).
leading_signs(Others, [], Others).

wrong(Stream, What) :- syntax_error(Stream, json(What)).

syntax_error(Stream, What) :-
    ( stream_property(Stream, position(_)) -> line_position(Stream, Column) ; true ),
    syntax_error(Stream, What, Column, []).

/* The place is at Column, and Behind has been read since then. Some streams do not know the place. */
syntax_error(Stream, What, Column, Behind) :-
    (   integer(Column)
    ->  character_count(Stream, Count0), length(Behind, N), Count is Count0-N,
        line_count(Stream, Line0), lines(Behind, Line0, Line),
        Place = stream(Stream, Line, Column, Count)
    ;   Place = stream(Stream)
    ),
    throw(error(syntax_error(What), Place)).

lines([], Line, Line).
lines([C|Cs], Line0, Line) :-
    ( C =:= 0'\n -> Line1 is Line0-1 ; Line1 = Line0 ), lines(Cs, Line1, Line).

:- multifile prolog:error_message//1.
prolog:error_message(syntax_error(json(What))) --> [ 'JSON syntax error: '-[] ], reason(What).

reason(illegal_json) --> !, [ 'A value is expected'-[] ].
reason(unexpected_end_of_file) --> !, [ 'Unexpected end of file'-[] ].
reason(illegal_array) --> !, [ 'A comma or a closing bracket is expected in an array'-[] ].
reason(illegal_object) --> !, [ 'A comma or a closing brace is expected in an object'-[] ].
reason(eof_in_string) --> !, [ 'End of file in a string'-[] ].
reason(hexdigit_expected) --> !, [ 'Four hexadecimal digits are expected after \\u'-[] ].
reason(illegal_string_escape) --> !, [ 'Illegal escape sequence in string'-[] ].
reason(illegal_surrogate_pair) --> !, [ 'Illegal escaped surrogate pair in string'-[] ].
reason(json_expected(Word)) --> !, [ '~w is expected'-[Word] ].
reason(What) --> [ '~w'-[What] ].

/* Writing. The options go with out/12: the stream, the steps of the indentation and of its tabs, the
 * highest code that the stream can hold, null, true and false, the key of a tag, what to do with an
 * infinite number and with a term that is no JSON, the options as they were given, and whether a hook
 * is there. */
json_write(Stream, Term) :- json_write(Stream, Term, []).
json_write(Stream, Term, Options) :- write_as(term, Stream, Term, Options).
json_write_dict(Stream, Dict) :- json_write_dict(Stream, Dict, []).
json_write_dict(Stream, Dict, Options) :- write_as(dict, Stream, Dict, Options).

write_as(Kind, Stream, Term, Options) :-
    ( acyclic_term(Term) -> true ; throw(error(domain_error(acyclic_term, Term), _)) ),
    checked(Options, layout_type, [indent-0, step-2, tab-8, width-72, serialize_unknown-false],
        [Indent, Step, Tab, Width, Unknown]),
    kind(Kind, Constants), '$append'(Constants, [tag-'', non_finite-error], Known),
    checked(Options, option_type, Known, [Null, True, False, _, Tag, Finite]),
    highest(Stream, Highest),
    (   predicate_property(json_write_hook(_, _, _, _), number_of_clauses(N)), N > 0 -> Hook = true
    ;   Hook = false
    ),
    Out = out(Stream, Step, Tab, Highest, Null, True, False, Tag, Finite, Unknown, Options, Hook),
    put(Term, Indent, Width, Out).

/* Not every stream can hold every character. */
highest(Stream, _) :- var(Stream), !,
    throw(error(instantiation_error, context(system:stream_pair/3, _))).
highest(Stream, Highest) :-
    ( stream_property(Stream, encoding(Encoding)) -> true ; Encoding = utf8 ),
    (   ( Encoding == iso_latin_1 ; Encoding == octet ) -> Highest = 255
    ;   Encoding == ascii -> Highest = 127
    ;   Encoding == text, setlocale(ctype, Locale, Locale), \+ of_unicode(Locale) -> Highest = 127
    ;   Highest = 0x10FFFF
    ).
of_unicode(Locale) :-
    upcase_atom(Locale, Name),
    ( sub_atom(Name, _, _, _, 'UTF-8') ; sub_atom(Name, _, _, _, 'UTF8') ), !.

/* put(+Term, +Indent, +Width, +Out): a line begins at Indent. With width 0 all goes on one line. */
put(Term, _, _, _) :- var(Term), !, throw(error(instantiation_error, _)).
put(Term, _, _, Out) :- atomic(Term), Term \== [], !, put_other(Term, Out).
put(Term, Indent, Width, Out) :- is_list(Term), !,
    arg(1, Out, Stream), array(Term, Indent, Width, Stream, Out).
put(json(Members), Indent, Width, Out) :- !,
    ( is_list(Members) -> true ; no_list(Members) ), pairs(Members, Pairs),
    braces(Pairs, Indent, Width, Out).
put(Dict, Indent, Width, Out) :- is_dict(Dict, Tag), !,
    ( json_dict_pairs(Dict, Pairs0) -> true ; dict_pairs(Dict, _, Pairs0) ),
    arg(8, Out, Key),
    ( Key \== '', nonvar(Tag) -> Pairs = [Key-Tag|Pairs0] ; Pairs = Pairs0 ),
    braces(Pairs, Indent, Width, Out).
put(Term, _, _, Out) :- put_other(Term, Out).

put_other(Term, Out) :-
    arg(12, Out, true), arg(1, Out, Stream), arg(11, Out, Options),
    json_write_hook(Term, Stream, Out, Options), !.
put_other(Term, Out) :- number(Term), !, arg(1, Out, Stream), put_number(Term, Stream, Out).
put_other(Term, Out) :- constant(Term, Out, Word), !, arg(1, Out, Stream), write(Stream, Word).
put_other(Term, Out) :- ( atom(Term) ; string(Term) ), !, put_text(Term, Out).
put_other(#(Term), Out) :- !,
    ( ( atom(Term) ; string(Term) ) -> put_text(Term, Out) ; as_text(Term, Out) ).
put_other(Term, Out) :- arg(10, Out, true), !, as_text(Term, Out).
put_other(Term, _) :- throw(error(type_error(json_term, Term), _)).

as_text(Term, Out) :- term_string(Term, Text), put_text(Text, Out).

no_list(List) :- '$skip_list'(_, List, End), var(End), !, throw(error(instantiation_error, _)).
no_list(List) :- throw(error(type_error(list, List), _)).

constant(Term, Out, null) :- arg(5, Out, Null), Term == Null.
constant(Term, Out, true) :- arg(6, Out, True), Term == True.
constant(Term, Out, false) :- arg(7, Out, False), Term == False.

pairs([], []).
pairs([Member|Members], [Name-Value|Pairs]) :- pair(Member, Name, Value), pairs(Members, Pairs).

pair(Member, Name, Value) :- nonvar(Member), named(Member, Name, Value), !.
pair(Member, _, _) :- throw(error(type_error(pair, Member), _)).
named(Name=Value, Name, Value) :- !.
named(Name-Value, Name, Value) :- !.
named(Member, Name, Value) :- compound(Member), compound_name_arguments(Member, Name, [Value]).

array(Values, Indent, Width, Stream, Out) :-
    space(Stream, Indent), put_char(Stream, '['),
    (   on_a_line(Values, Indent, Width, Out)
    ->  ( Values = [] -> true ; row(Values, Indent, Stream, Out), put_char(Stream, ' ') )
    ;   arg(2, Out, Step), Next is Indent+Step, column(Values, Next, Width, Stream, Out),
        new_line(Stream, Indent, Out)
    ),
    put_char(Stream, ']').

row(Values, Indent, Stream, Out) :-
    (   numbers_text(Values, ", ", Out, Text) -> write(Stream, Text)
    ;   side_by_side(Values, Indent, Stream, Out)
    ).
side_by_side([Value|Values], Indent, Stream, Out) :-
    put(Value, Indent, 0, Out),
    ( Values = [] -> true ; write(Stream, ', '), side_by_side(Values, Indent, Stream, Out) ).

column(Values, Indent, Width, Stream, Out) :-
    (   Values = [_|_], line_start(Indent, Out, Start), string_concat(",", Start, Between),
        numbers_text(Values, Between, Out, Text)
    ->  write(Stream, Start), write(Stream, Text)
    ;   one_below_the_other(Values, Indent, Width, Stream, Out)
    ).
one_below_the_other([], _, _, _, _).
one_below_the_other([Value|Values], Indent, Width, Stream, Out) :-
    new_line(Stream, Indent, Out), put(Value, Indent, Width, Out),
    (   Values = [] -> true
    ;   put_char(Stream, ','), one_below_the_other(Values, Indent, Width, Stream, Out)
    ).

/* The text of values that all are numbers and finite, made in one step. */
numbers_text(Values, Between, Out, Text) :-
    arg(12, Out, false), \+ ( '$member'(Value, Values), \+ number(Value) ),
    atomics_to_string(Values, Between, Text), split_string(Text, "", "0123456789+-.e, \t\n", [""]).

braces(Pairs, Indent, Width, Out) :-
    arg(1, Out, Stream), space(Stream, Indent), put_char(Stream, '{'),
    (   on_a_line(object(Pairs), Indent, Width, Out)
    ->  row_of_pairs(Pairs, Indent, Stream, Out)
    ;   arg(2, Out, Step), Next is Indent+Step, column_of_pairs(Pairs, Next, Width, Stream, Out),
        new_line(Stream, Indent, Out)
    ),
    put_char(Stream, '}').

row_of_pairs([], _, _, _).
row_of_pairs([Name-Value|Pairs], Indent, Stream, Out) :-
    put_name(Name, Out), put_char(Stream, ':'), put(Value, Indent, 0, Out),
    ( Pairs = [] -> true ; put_char(Stream, ','), row_of_pairs(Pairs, Indent, Stream, Out) ).

column_of_pairs([], _, _, _, _).
column_of_pairs([Name-Value|Pairs], Indent, Width, Stream, Out) :-
    new_line(Stream, Indent, Out), put_name(Name, Out), put_char(Stream, ':'),
    put(Value, Indent, Width, Out),
    ( Pairs = [] -> true ; put_char(Stream, ','), column_of_pairs(Pairs, Indent, Width, Stream, Out) ).

/* A bracket stands at the beginning of a line or after a space. */
space(Stream, Indent) :-
    line_position(Stream, Column),
    ( ( Column =:= 0 ; Column =:= Indent ) -> true ; put_char(Stream, ' ') ).

new_line(Stream, Indent, Out) :- line_start(Indent, Out, Start), write(Stream, Start).
line_start(Indent, Out, Start) :-
    arg(3, Out, Tab), Tabs is Indent // Tab, Spaces is Indent mod Tab,
    format(string(Start), "\n~*c~*c", [Tabs, 0'\t, Spaces, 0'\s]).

/* Whether a value has room behind the indentation. The place of its name does not count, nor do the
 * escapes in a text, nor the tag of a dict inside. */
on_a_line(_, _, 0, _) :- !.
on_a_line(Value, Indent, Width, Out) :- Room is Width-Indent, Room > 0, room(Value, Room, _, Out).

room(Value, _, _, _) :- var(Value), !, throw(error(instantiation_error, _)).
room([], R0, R, _) :- !, R is R0-2, R >= 0.
room(object(Pairs), R0, R, Out) :- !, R1 is R0-2, R1 >= 0, room_of_pairs(Pairs, R1, R, Out).
room([V|Vs], R0, R, Out) :- is_list(Vs), !, R1 is R0-2, R1 >= 0, room_of_row([V|Vs], R1, R, Out).
room(json(Members), R0, R, Out) :- is_list(Members), !,
    pairs(Members, Pairs), room(object(Pairs), R0, R, Out).
room(Dict, R0, R, Out) :- is_dict(Dict), !, dict_pairs(Dict, _, Pairs), room(object(Pairs), R0, R, Out).
room(Value, R0, R, Out) :- size(Value, Out, R0, N), R is R0-N, R >= 0.

room_of_row([V|Vs], R0, R, Out) :-
    room(V, R0, R1, Out), ( Vs = [] -> R = R1 ; R2 is R1-2, R2 >= 0, room_of_row(Vs, R2, R, Out) ).
room_of_pairs([], R, R, _).
room_of_pairs([Name-Value|Pairs], R0, R, Out) :-
    ( name(Name) -> string_length(Name, N) ; N = 0 ), R1 is R0-N-4, R1 >= 0, room(Value, R1, R2, Out),
    ( Pairs = [] -> R = R2 ; R3 is R2-2, R3 >= 0, room_of_pairs(Pairs, R3, R, Out) ).

size(Value, Out, Most, N) :-
    (   number(Value) -> ( float(Value), infinite(Value) -> N = 9 ; write_length(Value, N, []) )
    ;   constant(Value, Out, Word) -> atom_length(Word, N)
    ;   ( atom(Value) ; string(Value) ) -> string_length(Value, N0), N is N0+2
    ;   Value = @(Word) -> write_length(Word, N, [max_length(Most)])
    ;   write_length(Value, N0, [max_length(Most)]), N is N0+2
    ).
infinite(X) :- ( X =\= X ; X =:= inf ; X =:= -inf ), !.

put_number(N, Stream, Out) :-
    (   integer(N) -> write(Stream, N)
    ;   rational(N) -> F is float(N), write(Stream, F)
    ;   infinite(N) -> arg(9, Out, How), infinite(How, N, Word), write(Stream, Word)
    ;   write(Stream, N)
    ).
infinite(error, N, _) :- throw(error(domain_error(json_number, N), _)).
infinite(null, _, null).
infinite(json5, N, Word) :- ( N > 0 -> Word = 'Infinity' ; N < 0 -> Word = '-Infinity' ; Word = 'NaN' ).

put_name(Name, Out) :-
    (   integer(Name) -> number_string(Name, Text), put_text(Text, Out)
    ;   name(Name) -> put_text(Name, Out)
    ;   no_name(Name)
    ).
name(Name) :- ( atom(Name) ; string(Name) ; integer(Name) ), !.
no_name(Name) :- var(Name), !, throw(error(instantiation_error, context(json:json_write_string/2, _))).
no_name(Name) :- throw(error(type_error(string, Name), context(json:json_write_string/2, _))).

/* A text between quotes. Most have nothing to escape and are written in one step. */
put_text(Text, Out) :-
    arg(1, Out, Stream), arg(4, Out, Highest), special(Special), put_char(Stream, '"'),
    (   Highest =:= 0x10FFFF, split_string(Text, Special, "", [_]) -> write(Stream, Text)
    ;   setup_call_cleanup(open_string(Text, In), put_parts(In, Special, Highest, Stream), close(In))
    ),
    put_char(Stream, '"').

special("\"\\<\u2028\u2029\
\000\\001\\002\\003\\004\\005\\006\\007\\010\\011\\012\\013\\014\\015\\016\\017\\
\020\\021\\022\\023\\024\\025\\026\\027\\030\\031\\032\\033\\034\\035\\036\\037\").

put_parts(In, Special, Highest, Stream) :-
    read_string(In, Special, "", End, Part), put_part(Highest, Part, Stream),
    ( End =:= -1 -> true ; put_escape(End, In, Stream), put_parts(In, Special, Highest, Stream) ).

put_part(0x10FFFF, Part, Stream) :- !, write(Stream, Part).
put_part(Highest, Part, Stream) :- string_codes(Part, Codes), put_codes(Codes, Highest, Stream).

put_codes([], _, _).
put_codes([C|Cs], Highest, Stream) :-
    (   C =< Highest -> put_code(Stream, C), put_codes(Cs, Highest, Stream)
    ;   Reason = 'Encoding cannot represent character',
        throw(error(io_error(write, Stream), context(json:json_write_string/2, Reason)))
    ).

put_escape(0'<, In, Stream) :- !,
    peek_code(In, C),
    (   C =:= 0'/ -> get_code(In, _), write(Stream, '<\\/')
    ;   C =:= 0'! -> get_code(In, _), write(Stream, '<\\u0021')
    ;   put_char(Stream, '<')
    ).
put_escape(C, _, Stream) :- C =\= 0'/, escape(Letter, C), !,
    put_char(Stream, '\\'), put_code(Stream, Letter).
put_escape(C, _, Stream) :- format(Stream, '\\u~|~`0t~16r~4+', [C]).

/* Conversion from and to other texts. */
atom_json_term(Text, Term, Options) :-
    convert(Text, Term, Options, json_read, json_write, [atom, string, codes, chars]).
atom_json_dict(Text, Dict, Options) :-
    convert(Text, Dict, Options, json_read_dict, json_write_dict, [atom, string, codes]).

convert(Text, Term, Options, Read, _, _) :- nonvar(Text), !,
    setup_call_cleanup(open_string(Text, In), call(Read, In, Term, Options), close(In)).
convert(_, Term, _, _, _, _) :- var(Term), !, throw(error(instantiation_error, _)).
convert(Text, Term, Options, _, Write, Types) :-
    select_option(as(Type), Options, Rest, atom),
    ( var(Type) -> Type = atom ; Type == chars -> true ; must_have(oneof(Types), Type) ),
    Sink =.. [Type, Text], with_output_to(Sink, ( current_output(Out), call(Write, Out, Term, Rest) )).

/* Whether a term is what json_read/3 can give. */
is_json_term(Term) :- is_json_term(Term, []).
is_json_term(Term, Options) :-
    kind(term, Known), checked(Options, option_type, Known, [Null, True, False, _]), acyclic_term(Term),
    is_json(Term, [Null, True, False]).

is_json(Term, _) :- var(Term), !, fail.
is_json(Term, _) :- ( atomic(Term) -> ( atom(Term) ; string(Term) ; number(Term) ; Term == [] ) ), !.
is_json(json(Members), Constants) :- is_list(Members), !, are_members(Members, Constants).
is_json(Term, Constants) :- is_list(Term), !, are_json(Term, Constants).
is_json(Term, Constants) :- '$member'(Constant, Constants), Constant == Term, !.

are_json([], _).
are_json([Term|Terms], Constants) :- is_json(Term, Constants), are_json(Terms, Constants).
are_members([], _).
are_members([Member|Members], Constants) :-
    nonvar(Member), Member = (Name=Value), atom(Name), is_json(Value, Constants),
    are_members(Members, Constants).
