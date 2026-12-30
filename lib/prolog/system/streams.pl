:- module(system_streams, [
    see/1, seeing/1, seen/0, tell/1, append/1, telling/1, told/0,
    get/1, get/2, get0/1, get0/2, skip/1, skip/2, put/1, put/2, ttyflush/0,
    stream_position_data/3
]).

/* Edinburgh input and output: a file is opened when it is first named, and
 * naming it again continues where it was. */
:- dynamic(opened/3).

see(File) :- redirect(File, read).
tell(File) :- redirect(File, write).
append(File) :- redirect(File, append).

redirect(File, _) :- var(File), !, throw(error(instantiation_error, _)).
redirect(user, Mode) :- !, standard(Mode, Stream), use(Mode, Stream).
redirect(File, Mode) :- is_stream(File), !, use(Mode, File).
redirect(File, _) :- \+ atom(File), File \== [], !, throw(error(type_error(atom, File), _)).
redirect(File, Mode) :- already(File, Mode, Stream), !, use(Mode, Stream).
redirect(File, Mode) :-
    open(File, Mode, Stream),
    use(Mode, Stream),
    assertz(opened(File, Mode, Stream)).

already(File, Mode, Stream) :-
    direction(Mode, Direction),
    opened(File, Before, Stream),
    direction(Before, Direction),
    is_stream(Stream), !.

direction(read, input).
direction(write, output).
direction(append, output).

standard(read, user_input).
standard(write, user_output).
standard(append, user_output).

use(read, Stream) :- !, set_input(Stream).
use(_, Stream) :- set_output(Stream).

seeing(Stream) :- current_input(Now), named(Now, user_input, Stream).
telling(Stream) :-
    (   var(Stream) -> current_output(Now), named(Now, user_output, Stream)
    ;   uninstantiation_error(Stream)
    ).

named(Now, Alias, Stream) :- stream_property(Now, alias(Alias)), !, Stream = user.
named(Now, _, Now).

seen :- current_input(Now), finish(Now, user_input), set_input(user_input).
told :- current_output(Now), finish(Now, user_output), set_output(user_output).

finish(Now, _) :-
    stream_property(Now, alias(Alias)),
    memberchk(Alias, [user_input, user_output, user_error]), !.
finish(Now, _) :- retractall(opened(_, _, Now)), close(Now).

/* Characters, each as its code. */
get0(Code) :- get_code(Code).
get0(Stream, Code) :- get_code(Stream, Code).

get(Code) :- current_input(Stream), get(Stream, Code).
get(Stream, Code) :- peek_code(Stream, Next), Next > 0, code_type(Next, space), !,
    get_code(Stream, _), get(Stream, Code).
get(Stream, Code) :- get_code(Stream, Next), Code = Next.

skip(Char) :- current_input(Stream), skip(Stream, Char).
skip(Stream, Char) :- code(Char, Code), skip_to(Stream, Code).

skip_to(Stream, Code) :- repeat, get_code(Stream, Next), ( Next == Code ; Next == -1 ), !.

code(Char, _) :- var(Char), !, throw(error(instantiation_error, _)).
code(Char, Code) :- integer(Char), !,
    (   Char > 0x10ffff -> type_error(character, Char)
    ;   Char < 0 -> type_error(character_code, Char)
    ;   Code = Char
    ).
code(Char, Code) :- char_code(Char, Code).

put(Char) :- put_char(Char).
put(Stream, Char) :- put_char(Stream, Char).

ttyflush :- flush_output(user_output).

/* The fields of the term that stream_property/2 gives as a position. */
stream_position_data(_, Position, _) :- \+ compound(Position), !,
    ( var(Position) -> instantiation_error(Position) ; type_error(compound, Position) ).
stream_position_data(Field, Position, Value) :- nonvar(Field), !,
    ( field(Field, Position, Found) -> Value = Found
    ; throw(error(domain_error(stream_position_data, Field), _)) ).
stream_position_data(Field, Position, Value) :- field(Field, Position, Value).

field(char_count, '$stream_position'(Count, _, _, _), Count).
field(line_count, '$stream_position'(_, Count, _, _), Count).
field(line_position, '$stream_position'(_, _, Count, _), Count).
field(byte_count, '$stream_position'(_, _, _, Count), Count).
