/* One key at a time, and a copy of what is said at the terminal. */
:- module(system_terminal, [get_single_char/1, with_tty_raw/1, protocol/1, protocola/1,
                            noprotocol/0, protocolling/1, '$terminal_color'/2]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- meta_predicate with_tty_raw(0).
/* The file of the protocol, as it was given, and its stream. */
:- dynamic protocol_file/2.

/* A terminal gives a key at once, and does not show it. Other input gives the
 * first character of a line, and the rest of the line is skipped. */
get_single_char(Code) :-
    flush_output(user_output),
    (   stream_property(user_input, tty(true)) -> with_tty_raw(get_code(user_input, Code0))
    ;   key_of_line(Code0)
    ),
    Code = Code0.

key_of_line(Code) :-
    get_code(user_input, Code0),
    (   ( Code0 == 0'  ; Code0 == 0'\t ) -> key_of_line(Code)
    ;   Code = Code0,
        (   ( Code == 0'\n ; Code == -1 ) -> true ; skip(user_input, 0'\n)   )
    ).

/* While Goal runs, a terminal gives every key at once and shows none. */
with_tty_raw(Goal) :-
    setup_call_cleanup('$keys_singly'(true, Before), once(Goal), '$keys_singly'(Before, _)).

protocol(File) :- start(File, write, protocol/1).
protocola(File) :- start(File, append, protocola/1).

start(File, Mode, PI) :-
    noprotocol,
    (   var(File) -> throw(error(instantiation_error, context(system:PI, _)))
    ;   catch(text_to_string(File, Text), error(_, _), fail) -> atom_string(Name, Text)
    ;   throw(error(type_error(string, File), context(system:PI, _)))
    ),
    catch(open(Name, Mode, Stream), error(Error0, context(_, Why)),
          ( about(Error0, File, Error), throw(error(Error, context(system:PI, Why))) )),
    catch(assertz(protocol_file(Name, Stream)), Ball, ( close(Stream), throw(Ball) )),
    '$protocol'(Stream).

/* An error names the file as it was given. */
about(existence_error(Type, _), File, existence_error(Type, File)) :- !.
about(permission_error(Action, Type, _), File, permission_error(Action, Type, File)) :- !.
about(Error, _, Error).

noprotocol :-
    (   protocol_file(_, Stream)
    ->  '$protocol'([]), retractall(protocol_file(_, _)), close(Stream)
    ;   true
    ).

protocolling(File) :- protocol_file(Name, _), !, File = Name.

/* '$terminal_color'(+Which, -RGB): RGB is rgb(Red, Green, Blue), from 0.0 to
 * 1.0, for the foreground, the background or one of the first 16 colors of a
 * terminal like xterm. It is asked for it and answers as if it was typed, at
 * once or not at all. */
'$terminal_color'(Which, RGB) :-
    stream_property(user_input, tty(true)),
    stream_property(user_output, tty(true)),
    getenv('TERM', Terminal), sub_atom(Terminal, 0, _, _, xterm), !,
    color_number(Which, Number),
    (   with_tty_raw(color_answer(Number, Answer))
    ->  phrase(color(RGB0), Answer), !, RGB = RGB0
    ;   print_message(warning, ansi(no_xterm_get_colour)), fail
    ).

color_number(Which, Number) :-
    (   Which = foreground -> Number = 10
    ;   Which == background -> Number = 11
    ;   integer(Which), between(0, 15, Which) -> Number = Which
    ;   throw(error(type_error(between(0, 15), Which), _))
    ).

color_answer(Number, Answer) :-
    format(user_output, '\e]~d;?\a', [Number]),
    flush_output(user_output),
    format(codes(Start), '\e]~d;', [Number]),
    maplist(soon, Start),
    until_end(Answer).

soon(Code) :-
    wait_for_input([user_input], [_], 0.05),
    get_code(user_input, Code).

until_end(Codes) :-
    soon(Code), Code \== -1,
    (   Code == 0'\a -> Codes = []
    ;   Code == 0'\e -> soon(0'\\), Codes = []
    ;   Codes = [Code|Codes1], until_end(Codes1)
    ).

color(rgb(Red, Green, Blue)) -->
    "rgb:", part(_, Red), "/", part(_, Green), "/", part(_, Blue).
color(rgb(Red, Green, Blue)) -->
    "#", part(Length, Red), part(Length, Green), part(Length, Blue).

/* One to four hexadecimal digits are a part of the greatest number that has as
 * many. */
part(Length, Part) -->
    { member(Length, [1, 2, 3, 4]), length(Codes, Length) },
    digits(Codes, 0, Value),
    { Part is float(Value/(16**Length-1)) }.

digits([], Value, Value) --> [].
digits([Code|Codes], Value0, Value) -->
    [Code], { code_type(Code, xdigit(Weight)), Value1 is Value0*16+Weight },
    digits(Codes, Value1, Value).
