:- module(strings, [
    string_lines/2, dedent_lines/3, indent_lines/3, indent_lines/4, interpolate_string/4, string/4
]).
:- use_module(library(quasi_quotations)).
:- quasi_quotation_syntax(string).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).

:- meta_predicate(indent_lines(1, +, +, -)).
:- meta_predicate(interpolate_string(:, -, +, +)).

/* A line ends with a newline. The last one may lack it, so a text has its
 * lines and an End, which is "\n" or "". */
split_lines(Text, Lines, End) :-
    split_string(Text, "\n", "", Parts),
    ( append(Before, [""], Parts) -> Lines = Before, End = "\n" ; Lines = Parts, End = "" ).
join_lines([], _, "") :- !.
join_lines(Lines, End, Text) :-
    atomics_to_string(Lines, "\n", Joined), string_concat(Joined, End, Text).

string_lines(String, Lines) :-
    nonvar(String), !,
    '$text'(String, 2, string, Text),
    split_lines(Text, Whole, End),
    ( Lines = Whole -> true ; End == "\n", append(Whole, [""], Lines) ).
string_lines(String, Lines) :-
    must_be(list, Lines),
    texts(Lines, Texts),
    join_lines(Texts, "\n", String).

texts([], []).
texts([Line|Lines], [Text|Texts]) :- '$text'(Line, 1, text, Text), texts(Lines, Texts).

/* Remove the indentation that all lines share. A line of nothing but
 * indentation has no say in what they share, and may lose all of it. */
dedent_lines(In, Out, Options) :-
    '$text'(In, 2, string, Text),
    split_lines(Text, Lines, End),
    option(chars(Chars), Options, " \t"), string_codes(Chars, Allowed),
    margins(Lines, Allowed, Margins),
    ( option(tab(Tab), Options), nonvar(Tab) -> true ; Tab = none ),
    ( shared(Margins, Tab, Shared) -> cut_margins(Margins, Tab, Shared, Cut) ; blank_lines(Margins, Cut) ),
    join_lines(Cut, End, Joined), Out = Joined.

/* margin(Codes, Rest) for each line. */
margins([], _, []).
margins([Line|Lines], Allowed, [margin(Codes, Rest)|Margins]) :-
    string_codes(Line, All), margin(All, Allowed, Codes, Tail), string_codes(Rest, Tail),
    margins(Lines, Allowed, Margins).
margin([Code|Codes], Allowed, [Code|Margin], Rest) :- memberchk(Code, Allowed), !, margin(Codes, Allowed, Margin, Rest).
margin(Rest, _, [], Rest).

/* What the lines share: the first codes of their margins, or with a tab
 * width a number of columns. It fails if every line is blank. */
shared([margin(_, "")|Margins], Tab, Shared) :- !, shared(Margins, Tab, Shared).
shared([margin(Codes, _)|Margins], Tab, Shared) :- extent(Tab, Codes, Extent), shared(Margins, Tab, Extent, Shared).
shared([], _, Shared, Shared).
shared([margin(_, "")|Margins], Tab, Shared0, Shared) :- !, shared(Margins, Tab, Shared0, Shared).
shared([margin(Codes, _)|Margins], Tab, Shared0, Shared) :-
    extent(Tab, Codes, Extent),
    ( Tab == none -> common(Shared0, Extent, Shared1) ; Shared1 is min(Shared0, Extent) ),
    shared(Margins, Tab, Shared1, Shared).

extent(none, Codes, Codes) :- !.
extent(Tab, Codes, Column) :- columns(Codes, Tab, 0, Column).
columns([], _, Column, Column).
columns([Code|Codes], Tab, Column0, Column) :- next_column(Code, Tab, Column0, Column1), columns(Codes, Tab, Column1, Column).
next_column(Code, Tab, Column0, Column) :-
    ( Code =:= 0'\t -> Column is (Column0//Tab+1)*Tab ; Column is Column0+1 ).

common([Code|Xs], [Code|Ys], Shared) :- !, Shared = [Code|Rest], common(Xs, Ys, Rest).
common(_, _, []).

cut_margins([], _, _, []).
cut_margins([margin(Codes, Rest)|Margins], Tab, Shared, [Line|Lines]) :-
    ( Tab == none -> ( append(Shared, Left, Codes) -> true ; Left = [] ) ; past(Codes, Tab, 0, Shared, Left) ),
    string_codes(Margin, Left), string_concat(Margin, Rest, Line),
    cut_margins(Margins, Tab, Shared, Lines).
/* What is left of a margin after some columns. A tab across that place leaves
 * spaces. */
past(Codes, _, Column, Shared, Left) :- Column >= Shared, !, spaces(Column-Shared, Codes, Left).
past([], _, _, _, []).
past([Code|Codes], Tab, Column0, Shared, Left) :-
    next_column(Code, Tab, Column0, Column), past(Codes, Tab, Column, Shared, Left).
spaces(Count, Rest, Rest) :- Count =:= 0, !.
spaces(Count, Rest, [0' |Spaces]) :- Fewer is Count-1, spaces(Fewer, Rest, Spaces).

blank_lines([], []).
blank_lines([_|Margins], [""|Lines]) :- blank_lines(Margins, Lines).

/* Put Prefix before each line that is not blank, or that Goal accepts. */
indent_lines(Prefix, In, Out) :- indent_lines(strings:not_blank, Prefix, In, Out).
not_blank(Line) :- \+ split_string(Line, "", " \t", [""]).

indent_lines(Goal, Prefix, In, Out) :-
    '$text'(In, 2, string, Text), '$text'(Prefix, 1, text, Before),
    split_lines(Text, Lines, End),
    indented(Lines, Goal, Before, Indented),
    join_lines(Indented, End, Joined), Out = Joined.
indented([], _, _, []).
indented([Line|Lines], Goal, Prefix, [New|News]) :-
    ( call(Goal, Line) -> string_concat(Prefix, Line, New) ; New = Line ),
    indented(Lines, Goal, Prefix, News).

% An initial newline introduces a block. Without arguments the result is
% literal text. With arguments the usual dict function expands the template
% when the enclosing goal runs and can see its caller's variable bindings.
string(Content, Args, Names, Result) :-
    with_quasi_quotation_input(Content, S, read_string(S, _, Raw)),
    ( string_concat("\n", Body, Raw)
    -> dedent_lines(Body, Text, [chars(" \t|"),tab(8)])
    ; Text=Raw ),
    ( Args == [] -> Result=Text
    ; quasi_quotations:'$quotation_names'(Names,Args,Map),
      string_codes(Text,Codes),pieces(Codes,Plain,Plain,template,none,Parts),
      compound_name_arguments(Result,'.',[strings{type:string},exec(Parts,Map)]) ).

/* Replace {Name} by the value of Name in Map, and {Name,Default} by Default if
 * Map lacks it. With the option goals(true), {@Goal} becomes what Goal writes. */
interpolate_string(Module:In, Out, Map, Options) :-
    '$text'(In, 3, string, Text), string_codes(Text, Codes),
    must_be(list_or_partial_list, Map),
    ( option(goals(true), Options) -> Goals = Module ; Goals = none ),
    pieces(Codes, Plain, Plain, render(Map), Goals, Pieces),
    atomics_to_string(Pieces, Joined), Out = Joined.

/* The codes since the last piece are the list Plain up to its open Tail. */
pieces([], Plain, [], _, _, Parts) :-
    ( Plain == [] -> Parts=[] ; string_codes(Text, Plain),Parts=[Text] ).
pieces([0'{|Codes], Plain, [], Mode, Goals, [Before, Text|Pieces]) :-
    field(Codes, Goals, Field, Rest), !,
    string_codes(Before, Plain),
    field_part(Mode, Field, Text),
    pieces(Rest, Next, Next, Mode, Goals, Pieces).
pieces([Code|Codes], Plain, [Code|Tail], Mode, Goals, Pieces) :- pieces(Codes, Plain, Tail, Mode, Goals, Pieces).

field_part(render(Map), Field, Text) :- field_text(Field, Map, Text).
field_part(template, value(Name, Default), Part) :-
    ( Default == none -> Part=var(Name) ; Part=var(Name,Default) ).

field([0'@|Codes], Module, output(Module, Source), Rest) :- !,
    Module \== none, append(Goal, [0'}|Rest], Codes), !,
    string_codes(Source, Goal).
field([First|Codes], _, value(Name, Default), Rest) :-
    code_type(First, prolog_var_start),
    name(Codes, More, After), atom_codes(Name, [First|More]),
    ( After = [0'}|Rest] -> Default = none
    ; After = [0',|Others], append(Text, [0'}|Rest], Others) -> string_codes(Default, Text) ).

field_text(output(Module, Source), _, Text) :-
    term_string(Goal, Source), with_output_to(string(Text), Module:Goal).
field_text(value(Name, Default), Map, Text) :-
    ( memberchk(Name=Value, Map) -> format(string(Text), "~w", [Value])
    ; Default == none -> existence_error(template_var, Name)
    ; Text = Default ).

/* The function on dicts that a template in a clause stands for. Its Parts are
 * texts, var(Name) and var(Name, Default). */
exec(Parts, Map, _, Text) :- part_texts(Parts, Map, Texts), atomics_to_string(Texts, Text).
part_texts([], _, []).
part_texts([Part|Parts], Map, [Text|Texts]) :-
    ( Part = var(Name) -> field_text(value(Name, none), Map, Text)
    ; Part = var(Name, Default) -> field_text(value(Name, Default), Map, Text)
    ; Text = Part ),
    part_texts(Parts, Map, Texts).

name([Code|Codes], [Code|Name], Rest) :- code_type(Code, prolog_identifier_continue), !, name(Codes, Name, Rest).
name(Rest, [], Rest).
