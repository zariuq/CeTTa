/* Colours, other attributes of text and links on a terminal that follows
 * ECMA-48. Output that is no terminal, or for which the flag color_term or
 * hyperlink_term is not true, stays plain text. */
:- module(ansi_term, [ansi_format/3, ansi_format/4, ansi_sgr/2, ansi_get_color/2,
                      ansi_hyperlink/2, ansi_hyperlink/3]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(utf8)).

/* Terminals that are known to show links. */
links_shown :- getenv('VTE_VERSION', Text), atom_number(Text, Version), Version >= 5000, !.
links_shown :- getenv('TERM_PROGRAM', Name), memberchk(Name, ['iTerm.app', 'WezTerm', vscode]), !.
links_shown :- member(Name, ['KITTY_WINDOW_ID', 'KONSOLE_VERSION', 'WT_SESSION']), getenv(Name, _), !.

:- multifile prolog:console_color/2, prolog:console_color/3, prolog:theme/1,
             prolog:theme_base/2, tty_url_hook/2.

/* Colours are for somebody who sits at a terminal that can show them. */
colors_shown :-
    \+ getenv('TERM', dumb),
    \+ ( member(Name, [user_input, user_output, user_error]),
         \+ ( stream_property(Stream, alias(Name)), stream_property(Stream, tty(true)) ) ).

:- ( colors_shown -> Colors = true ; Colors = false ),
   create_prolog_flag(color_term, Colors, [type(boolean), keep(true)]).
:- ( links_shown -> Links = true ; Links = false ),
   create_prolog_flag(hyperlink_term, Links, [type(boolean), keep(true)]).

/* ansi_format(+Attributes, +Format, +Args): as format/2, with an attribute, a
 * list of attributes, or those that a class such as error or comment has. */
ansi_format(Attributes, Format, Args) :-
    ansi_format(current_output, Attributes, Format, Args).

ansi_format(Stream, Attributes, Format, Args) :-
    (   on_terminal(Stream, color_term),
        attributes(Attributes, Plain, Link), Link-Plain \== none-[]
    ->  sgr(Plain, Sequence),
        unseen(Stream, Sequence),
        (   Link = href(Location), begin_link(Stream, Location)
        ->  format(Stream, Format, Args),
            end_link(Stream)
        ;   format(Stream, Format, Args)
        ),
        unseen(Stream, "\e[0m")
    ;   format(Stream, Format, Args)
    ).

/* ansi_sgr(+Attributes, -Sequence): what turns the attributes on. It is empty
 * if there is nothing to turn on or the flag color_term is not true. */
ansi_sgr(Attributes, Sequence) :-
    (   current_prolog_flag(color_term, true),
        attributes(Attributes, Plain, Link), Link-Plain \== none-[]
    ->  sgr(Plain, Sequence)
    ;   Sequence = ""
    ).

/* ansi_get_color(+Which, -RGB): the terminal says what its color foreground or
 * background, or one from 0 to 15, looks like. No terminal, no answer. */
ansi_get_color(Which, RGB) :- '$terminal_color'(Which, RGB).

on_terminal(Stream, Flag) :-
    current_prolog_flag(Flag, true),
    stream_property(Stream, tty(true)), !.

/* A control sequence takes no column. */
unseen(Stream, Sequence) :-
    line_position(Stream, Column),
    write(Stream, Sequence),
    set_stream(Stream, line_position(Column)).

/* Lists of attributes may be nested. */
sgr(Attributes, Sequence) :-
    codes_of(Attributes, Codes, []),
    atomic_list_concat(Codes, ;, Parameters),
    string_concat("\e[", Parameters, Sequence0),
    string_concat(Sequence0, "m", Sequence).

codes_of(Attributes, Codes, Rest) :-
    (   nonvar(Attributes), Attributes = [First|Others]
    ->  codes_of(First, Codes, Codes1), codes_of(Others, Codes1, Rest)
    ;   Attributes == [] -> Codes = Rest
    ;   nonvar(Attributes), code_of(Attributes, Codes0) -> append(Codes0, Rest, Codes)
    ;   no_attribute(Attributes)
    ).

/* attributes(+Attributes, -List, -Link): the attributes and, apart from them,
 * the first link that stands among them, or none. What the program says of them
 * comes first, for a single attribute, a list or a class. */
attributes(Attributes, _, _) :- var(Attributes), !, instantiation_error(Attributes).
attributes(Attributes, List, Link) :-
    (   user:message_property(Attributes, color(Found)) -> true
    ;   class_attributes(Attributes, Found) -> true
    ;   ( Attributes == [] ; Attributes = [_|_] ; code_of(Attributes, _) ) -> Found = Attributes
    ;   no_attribute(Attributes)
    ),
    ( ( Found == [] ; nonvar(Found), Found = [_|_] ) -> List0 = Found ; List0 = [Found] ),
    ( without_link(List0, Link, List) -> true ; List = List0, Link = none ).

without_link(Attributes, Link, Rest) :-
    nonvar(Attributes), Attributes = [First|Others],
    (   nonvar(First), First = href(_) -> Link = First, Rest = Others
    ;   Rest = [First|Rest1], without_link(Others, Link, Rest1)
    ).

/* The attributes of a class: those for any theme, those of the theme in use and
 * of the themes that it varies, or the ones below. */
class_attributes(Class, Attributes) :- prolog:console_color(Class, Attributes), !.
class_attributes(Class, Attributes) :-
    '$current_theme'(Theme),
    of_theme(Theme, Class, Attributes), !.
class_attributes(Class, Attributes) :- default_attributes(Class, Attributes), !.

of_theme(Theme, Class, Attributes) :- prolog:console_color(Theme, Class, Attributes), !.
of_theme(Theme, Class, Attributes) :-
    prolog:theme_base(Theme, Base),
    of_theme(Base, Class, Attributes).

default_attributes(var, fg(red)).
default_attributes(code, fg(blue)).
default_attributes(comment, fg(green)).
default_attributes(warning, fg(red)).
default_attributes(error, [bold, fg(red)]).
default_attributes(prompt, bold).
default_attributes(input, []).
default_attributes(answer(_), []).
default_attributes(binding(name), bold).
default_attributes(truth(false), [bold, fg(red)]).
default_attributes(truth(true), bold).
default_attributes(truth(undefined), [bold, fg(cyan)]).
default_attributes(frame(level), bold).
default_attributes(goal(_, _), []).
default_attributes(predicate(Kind), [italic, fg(Color)]) :- predicate_color(Kind, Color).
default_attributes(port(Port), [bold, fg(Color)]) :- port_color(Port, Color).
default_attributes(message(Class), Attributes) :-
    ( message_color(Class, Color) -> Attributes = fg(Color) ; default_attributes(Class, Attributes) ).

message_color(informational, green).
message_color(information, green).
message_color(debug(_), blue).

predicate_color(built_in, cyan).
predicate_color(iso, cyan).
predicate_color(foreign, cyan).
predicate_color(library(_), green).
predicate_color(module(_), green).
predicate_color(user, default).
predicate_color(undefined, red).

port_color(call, green).
port_color(exit, green).
port_color(fail, red).
port_color(redo, yellow).
port_color(unify, blue).
port_color(exception, magenta).

/* A part that is missing is another error only if it could make an attribute. */
no_attribute(Attribute) :-
    \+ ground(Attribute),
    functor(Attribute, Name, _),
    ( var(Name) ; memberchk(Name, [fg, bg, hfg, hbg, fg8, bg8, font, href]) ), !,
    instantiation_error(Attribute).
no_attribute(Attribute) :- domain_error(sgr_code, Attribute).

code_of(reset, [0]).
code_of(bold, [1]).
code_of(faint, [2]).
code_of(italic, [3]).
code_of(underline, [4]).
code_of(blink(slow), [5]).
code_of(blink(rapid), [6]).
code_of(negative, [7]).
code_of(conceal, [8]).
code_of(crossed_out, [9]).
code_of(font(primary), [10]) :- !.
code_of(font(N), [Code]) :- integer(N), between(0, 10, N), Code is N+10.
code_of(fraktur, [20]).
code_of(underline(double), [21]).
code_of(intensity(normal), [22]).
code_of(framed, [51]).
code_of(encircled, [52]).
code_of(overlined, [53]).
code_of(ideogram(underline), [60]).
code_of(right_side_line, [60]).
code_of(right_side_line(double), [61]).
code_of(left_side_line, [62]).
code_of(ideogram(stress_marking), [64]).
code_of(fg(Color), Codes) :- color(Color, 30, 38, Codes).
code_of(bg(Color), Codes) :- color(Color, 40, 48, Codes).
code_of(hfg(Name), [Code]) :- color_number(Name, N), Code is N+90.
code_of(hbg(Name), [Code]) :- color_number(Name, N), Code is N+100.
code_of(fg8(Color), [38, 5, N]) :- color8(Color, N).
code_of(bg8(Color), [48, 5, N]) :- color8(Color, N).
code_of(fg(R, G, B), [38, 2, R, G, B]) :- maplist(byte, [R, G, B]).
code_of(bg(R, G, B), [48, 2, R, G, B]) :- maplist(byte, [R, G, B]).

/* A color is one of the eight names, default, or a text #RGB or #RRGGBB. */
color(Name, Base, _, [Code]) :- color_number(Name, N), !, Code is Base+N.
color(Text, _, Extended, [Extended, 2, R, G, B]) :-
    ( atom(Text) -> true ; string(Text) ),
    string_codes(Text, [0'#|Digits]),
    maplist([Code, N]>>code_type(Code, xdigit(N)), Digits, Ns),
    (   Ns = [R1, R0, G1, G0, B1, B0] -> true
    ;   Ns = [R0, G0, B0], [R1, G1, B1] = Ns
    ),
    R is R1*16+R0, G is G1*16+G0, B is B1*16+B0.

color_number(Name, N) :-
    atom(Name),
    nth0(N, [black, red, green, yellow, blue, magenta, cyan, white, _, default], Name0),
    Name0 == Name, !.

color8(N, N) :- integer(N), !, byte(N).
color8(h(Name), N) :- !, color_number(Name, N0), N0 < 8, N is N0+8.
color8(Name, N) :- color_number(Name, N).

byte(N) :- integer(N), between(0, 255, N).

/* ansi_hyperlink(+Stream, +Location, +Label): Label as a link to a URL, or to
 * a file given as File, File:Line or File:Line:Column. */
ansi_hyperlink(Stream, Location) :- ansi_hyperlink(Stream, Location, Location).

ansi_hyperlink(Stream, Location, Label) :-
    (   begin_link(Stream, Location)
    ->  format(Stream, '~w', [Label]),
        end_link(Stream)
    ;   format(Stream, '~w', [Label])
    ).

begin_link(Stream, Location) :-
    on_terminal(Stream, hyperlink_term),
    location_url(Location, URL),
    format(string(Sequence), "\e]8;;~w\e\\", [URL]),
    unseen(Stream, Sequence).

end_link(Stream) :- unseen(Stream, "\e]8;;\e\\").

/* How the parts of a message look on a terminal. A message whose kind has
 * attributes gets them as a whole. Its context then says how to end them, how
 * to start them again after a part with others, and how to paint the rest of a
 * line, which a background needs. */
:- multifile prolog:message_line_element/2.
prolog:message_line_element(Stream, Element) :-
    nonvar(Element),
    message_part(Element, Stream).

message_part(begin(Kind, Context), Stream) :-
    on_terminal(Stream, color_term),
    kind_attributes(Kind, Attributes), Attributes \== [],
    catch(sgr(Attributes, Start), error(_, _), fail),
    ( paints(Attributes) -> Erase = "\e[K" ; Erase = "" ),
    Context = ansi("\e[0m", Start, Erase),
    unseen(Stream, Start).
message_part(end(Context), Stream) :-
    nonvar(Context), Context = ansi(Reset, _, _),
    unseen(Stream, Reset).
message_part(nl(Context), Stream) :- erased(Context, Stream), nl(Stream).
message_part(flush(Context), Stream) :- erased(Context, Stream), flush_output(Stream).
message_part(eol(Context), Stream) :-
    erased(Context, Stream), Context = ansi(Reset, _, _),
    unseen(Stream, Reset).
message_part(ansi(Class, Format, Args), Stream) :-
    on_terminal(Stream, color_term),
    ansi_format(Stream, Class, Format, Args).
message_part(ansi(Class, Format, Args, Context), Stream) :-
    message_part(ansi(Class, Format, Args), Stream),
    again(Context, Stream).
message_part(url(Location), Stream) :-
    on_terminal(Stream, hyperlink_term),
    ansi_hyperlink(Stream, Location).
message_part(url(Location, Label), Stream) :-
    ( on_terminal(Stream, hyperlink_term) -> true ; on_terminal(Stream, color_term) ),
    linked(Label, Location, Stream).

linked(Label, Location, Stream) :- var(Label), !, ansi_hyperlink(Stream, Location, Label).
linked(ansi(Class, Format, Args, Context), Location, Stream) :- !,
    linked(ansi(Class, Format, Args), Location, Stream),
    again(Context, Stream).
linked(ansi(Class, Format, Args), Location, Stream) :- !,
    attributes(Class, Attributes, _),
    ansi_format(Stream, [href(Location)|Attributes], Format, Args).
linked(Format-Args, Location, Stream) :- !,
    format(string(Label), Format, Args),
    ansi_hyperlink(Stream, Location, Label).
linked(Label, Location, Stream) :- ansi_hyperlink(Stream, Location, Label).

erased(Context, Stream) :-
    nonvar(Context), Context = ansi(_, _, Erase),
    unseen(Stream, Erase).

again(Context, _) :- var(Context), !.
again(ansi(Reset, Start, _), Stream) :- unseen(Stream, Reset), unseen(Stream, Start).

/* What a program says of a kind of messages comes before what it says of the
 * class that such messages have. */
kind_attributes(Kind, Attributes) :-
    (   user:message_property(Kind, color(Attributes)) -> true
    ;   user:message_property(message(Kind), color(Attributes)) -> true
    ;   class_attributes(message(Kind), Attributes)
    ).

/* A background reaches the end of the line if it stands in a list. */
paints(Attributes) :-
    is_list(Attributes),
    member(Attribute, Attributes),
    memberchk(Attribute, [bg(_), hbg(_), bg8(_), bg(_, _, _)]), !.

location_url(Location, _) :- var(Location), !, instantiation_error(Location).
location_url(Location, URL) :- tty_url_hook(Location, URL), !.
location_url(File:Line:Column, URL) :- !,
    file_url(File, URL0),
    atomic_list_concat([URL0, #, Line, :, Column], URL).
location_url(File:Line, URL) :- !,
    file_url(File, URL0),
    atomic_list_concat([URL0, #, Line], URL).
location_url(Location, URL) :-
    (   is_url(Location) -> URL = Location
    ;   file_url(Location, URL)
    ).

is_url(Text) :-
    ( atom(Text) -> true ; string(Text) ),
    sub_string(Text, Before, _, _, "://"), !,
    Before > 1.

file_url(File, URL) :-
    ( compound(File) -> fail ; absolute_file_name(File, Path) ),
    atom_codes(Path, Codes),
    phrase(utf8_codes(Codes), Bytes),
    maplist(url_byte, Bytes, Parts),
    atomic_list_concat(['file://'|Parts], URL).

/* What a path in a URL cannot hold as it is becomes %xx. */
url_byte(Byte, Char) :-
    Byte < 0x80,
    char_code(Char, Byte),
    ( char_type(Char, alnum) -> true ; memberchk(Char, [/, -, '.', '_', ~, !, $, &, '\'', '(', ')', *, +, ',', ;, =, :, @]) ), !.
url_byte(Byte, Text) :- format(atom(Text), '%~|~`0t~16r~2+', [Byte]).
