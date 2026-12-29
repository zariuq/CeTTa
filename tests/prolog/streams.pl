% Streams: what a wrong argument does, where each step leaves a stream, how it ends, what
% its properties and aliases say, and how bytes and characters correspond.
:- use_module(laws).
:- use_module(library(filesex)).
:- discontiguous law/3.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.

% The warnings about bytes that are no character are not shown.
user:message_hook(io_warning(_, _), _, _).

:- dynamic place/1.
:- tmp_file(streams, D), make_directory(D), assertz(place(D)).
at(Name, Path) :- place(D), directory_file_path(D, Name, Path).
put_bytes(Name, Bytes) :-
    at(Name, P), open(P, write, S, [type(binary)]), maplist(put_byte(S), Bytes), close(S).
bytes_of(Name, Bytes) :- at(Name, P), read_file_to_codes(P, Bytes, [type(binary)]).

% How a goal ends: yes, no, or its error, in which a stream is written as s.
ends(Goal, End) :-
    catch(( Goal -> End = yes ; End = no ), error(E, _), plain(E, End)).
plain(T, s) :- nonvar(T), blob(T, stream), !.
plain(T, P) :-
    compound(T), compound_name_arguments(T, N, As), maplist(plain, As, Bs), !,
    compound_name_arguments(P, N, Bs).
plain(T, T).

% Streams that are read, by kind.
source(text, S) :- put_bytes(h, `hello`), at(h, P), open(P, read, S).
source(binary, S) :- put_bytes(h, `hello`), at(h, P), open(P, read, S, [type(binary)]).
source(string, S) :- open_string("hello", S).
source(empty, S) :- put_bytes(e, []), at(e, P), open(P, read, S).
source(zero, S) :- put_bytes(z, [0, 0'a]), at(z, P), open(P, read, S).
% How a goal ends that reads from S, and how many characters it has taken.
reads(Kind, S, Goal, End/Taken) :-
    source(Kind, S), ends(Goal, End), character_count(S, Taken), close(S).

% What is read is gone also if it is not what the caller wants, or can never be.
law((member(V, [_, h, "h", 104, a, -1, end_of_file, ab, "xy", 1.5, [], -2, 0xd800, f(x)]),
     reads(text, S, get_char(S, V), R)), R,
    [yes/1, yes/1, no/1, no/1, no/1, no/1, no/1, type_error(character, ab)/1,
     type_error(character, "xy")/1, type_error(character, 1.5)/1, type_error(character, [])/1,
     type_error(character_code, -2)/1, type_error(character_code, 55296)/1,
     type_error(character, f(x))/1]).
law((member(V, [_, h, "h", 104, a, -1, end_of_file, ab, "xy", 1.5, [], -2, 0xd800, f(x)]),
     reads(string, S, get_code(S, V), R)), R,
    [yes/1, no/1, no/1, yes/1, no/1, no/1, no/1, type_error(character, ab)/1,
     type_error(character, "xy")/1, type_error(character, 1.5)/1, type_error(character, [])/1,
     type_error(character_code, -2)/1, type_error(character_code, 55296)/1,
     type_error(character, f(x))/1]).
law((member(V, [_, h, "h", 104, [h], a, -1, end_of_file, ab, 1.5, [], -2, f(x)]),
     member(K, [text, string]), reads(K, S, peek_char(S, V), R)), R,
    [yes/0, yes/0, yes/0, yes/0, yes/0, yes/0, yes/0, yes/0, yes/0, yes/0, no/0, no/0, no/0, no/0, no/0,
     no/0, type_error(character, ab)/0, type_error(character, ab)/0, type_error(character, 1.5)/0,
     type_error(character, 1.5)/0, type_error(character, [])/0, type_error(character, [])/0,
     type_error(character_code, -2)/0, type_error(character_code, -2)/0, type_error(character, f(x))/0,
     type_error(character, f(x))/0]).
law((member(V, [_, h, "h", 104, [h], a, -1, end_of_file, ab, 1.5, [], -2, f(x)]),
     reads(text, S, peek_code(S, V), R)), R,
    [yes/0, yes/0, yes/0, yes/0, yes/0, no/0, no/0, no/0, type_error(character, ab)/0,
     type_error(character, 1.5)/0, type_error(character, [])/0, type_error(character_code, -2)/0,
     type_error(character, f(x))/0]).
law((member(V, [_, 104, 97, -1, 256, -2, h, 1.5, f(x)]), member(P, [get_byte, peek_byte]),
     G =.. [P, S, V], reads(binary, S, G, R)), R,
    [yes/1, yes/0, yes/1, yes/0, no/1, no/0, no/1, no/0, no/1, no/0, type_error(character_code, -2)/1,
     type_error(character_code, -2)/0, no/1, yes/0, type_error(character, 1.5)/1,
     type_error(character, 1.5)/0, type_error(character, f(x))/1, type_error(character, f(x))/0]).
law((member(V, [_, end_of_file, -1, h, 104, ab]), member(P, [get_char, get_code, peek_char, peek_code]),
     G =.. [P, S, V], reads(empty, S, G, R)), R,
    [yes/0, yes/0, yes/0, yes/0, yes/0, no/0, yes/0, yes/0, no/0, yes/0, yes/0, yes/0, no/0, no/0, no/0,
     no/0, no/0, no/0, no/0, no/0, type_error(character, ab)/0, type_error(character, ab)/0,
     type_error(character, ab)/0, type_error(character, ab)/0]).
law((member(V, [0, '\0\', "", '', a]), member(P, [get_char, get_code, peek_char, peek_code]),
     G =.. [P, S, V], reads(zero, S, G, R)), R,
    [no/1, yes/1, yes/0, yes/0, yes/1, no/1, yes/0, yes/0, type_error(character, "")/1,
     type_error(character, "")/1, type_error(character, "")/0, type_error(character, "")/0,
     type_error(character, '')/1, type_error(character, '')/1, type_error(character, '')/0,
     type_error(character, '')/0, no/1, no/1, no/0, no/0]).
law((member(P, [get_byte, peek_byte]), member(V, [_, h]), G =.. [P, S, V], reads(text, S, G, R)), R,
    [permission_error(input, text_stream, s)/0, permission_error(input, text_stream, s)/0,
     permission_error(input, text_stream, s)/0, permission_error(input, text_stream, s)/0]).
law((member(P, [get_char, get_code, peek_char, peek_code]), member(V, [_, foo]), G =.. [P, S, V],
     reads(binary, S, G, R)), R,
    [yes/1, type_error(character, foo)/1, yes/1, type_error(character, foo)/1, yes/0,
     type_error(character, foo)/0, yes/0, type_error(character, foo)/0]).

% Streams that are written, by kind, and the bytes they leave.
sink(text, []).
sink(binary, [type(binary)]).
sink(latin, [encoding(iso_latin_1)]).
writes(Kind, S, Goal, End/Bytes) :-
    sink(Kind, Options), at(o, P), open(P, write, S, Options), ends(Goal, End),
    close(S), bytes_of(o, Bytes).

law((member(V, [a, 0x159, 97, "x", [b], ab, _, 1.5, -1, f(x), [], '', end_of_file, 0xd800]),
     writes(text, S, put_char(S, V), R)), R,
    [yes/[97], yes/[197, 153], yes/[97], yes/[120], yes/[98], type_error(character, ab)/[],
     instantiation_error/[], type_error(character, 1.5)/[], type_error(character_code, -1)/[],
     type_error(character, f(x))/[], type_error(character, [])/[], type_error(character, '')/[],
     type_error(character, end_of_file)/[], type_error(character_code, 55296)/[]]).
law((member(V, [65, "x", [a], a, 256, -1, _, 1.5]), writes(binary, S, put_byte(S, V), R)), R,
    [yes/[65], type_error(byte, "x")/[], type_error(byte, [a])/[], type_error(byte, a)/[],
     type_error(byte, 256)/[], type_error(byte, -1)/[], instantiation_error/[],
     type_error(byte, 1.5)/[]]).
law((member(V, [65, "x", _]), writes(text, S, put_byte(S, V), R)), R,
    [permission_error(output, text_stream, s)/[], type_error(byte, "x")/[], instantiation_error/[]]).
law((member(V, [a, ab]), writes(binary, S, put_char(S, V), R)), R,
    [yes/[97], type_error(character, ab)/[]]).
law((member(V, [2, 1+1, 0, -1, "\t", 2.0, 1.5, 1r3, a, "ab", _]), writes(text, S, tab(S, V), R)), R,
    [yes/[32, 32], yes/[32, 32], yes/[], yes/[], yes/[32, 32, 32, 32, 32, 32, 32, 32, 32],
     type_error(integer_expression, 2.0)/[], type_error(integer_expression, 1.5)/[],
     type_error(integer_expression, 1r3)/[], type_error(evaluable, a/0)/[],
     type_error(character, "ab")/[], instantiation_error/[]]).
law((member(G, [nl(S), tab(S, 1), write(S, a), write_canonical(S, "a")]), writes(binary, S, G, R)), R,
    [yes/[10], yes/[32], yes/[97], yes/[34, 97, 34]]).
law((member(V, ['\u0159', 'a\u0159b', '\u00E9']), writes(latin, S, write(S, V), R)), R,
    [io_error(write, s)/[], io_error(write, s)/[97], yes/[233]]).

% What does not stand for a stream, and what does but is closed or goes the other way.
% How most of the goals end comes first, then those that end otherwise.
ended(Goals, Most-Others) :-
    findall(N/A-End, ( member(G, Goals), ends(G, End), functor(G, N, A) ), Ends),
    aggregate_all(max(Count, End), aggregate(count, Op^member(Op-End, Ends), Count), max(_, Most)),
    findall(Op-End, ( member(Op-End, Ends), End \== Most ), Others).
no_stream(_). no_stream(foo). no_stream(-12). no_stream("user_input"). no_stream(f(x)). no_stream([]).
no_stream(S) :- open_null_stream(S), close(S).
input_goals(S, [get_char(S, _), get_code(S, _), get_byte(S, _), peek_char(S, _), peek_code(S, _),
    peek_byte(S, _), read(S, _), read_term(S, _, []), read_string(S, 1, _),
    read_string(S, "", "", _, _), peek_string(S, 1, _), read_pending_codes(S, _, []),
    read_pending_chars(S, _, []), fill_buffer(S), set_input(S), at_end_of_stream(S),
    copy_stream_data(S, S), copy_stream_data(S, S, 1)]).
output_goals(S, [put_char(S, a), put_byte(S, 1), nl(S), tab(S, 1), write(S, a), writeln(S, a),
    print(S, a), writeq(S, a), write_canonical(S, a), write_term(S, a, []), format(S, "a", []),
    flush_output(S), set_output(S)]).
either_goals(S, [close(S), close(S, []), line_count(S, _), line_position(S, _), character_count(S, _),
    byte_count(S, _), set_stream(S, alias(x)), seek(S, 0, bof, _), stream_property(S, input),
    set_stream_position(S, '$stream_position'(0, 1, 0, 0)), set_end_of_stream(S), is_stream(S),
    wait_for_input([S], _, 0)]).
law((no_stream(S), input_goals(S, Gs), ended(Gs, T)), T,
    [instantiation_error-[], existence_error(stream, foo)-[], domain_error(stream_or_alias, -12)-[],
     domain_error(stream_or_alias, "user_input")-[], domain_error(stream_or_alias, f(x))-[],
     existence_error(stream, [])-[], existence_error(stream, s)-[]]).
law((no_stream(S), output_goals(S, Gs), ended(Gs, T)), T,
    [instantiation_error-[], existence_error(stream, foo)-[],
     domain_error(stream_or_alias, -12)-[format/3-type_error(output, -12)],
     domain_error(stream_or_alias, "user_input")-[format/3-type_error(output, "user_input")],
     domain_error(stream_or_alias, f(x))-[format/3-type_error(output, f(x))],
     existence_error(stream, [])-[], existence_error(stream, s)-[]]).
law((no_stream(S), either_goals(S, Gs), ended(Gs, T)), T,
    [instantiation_error-[stream_property/2-yes, is_stream/1-no],
     existence_error(stream, foo)-[is_stream/1-no],
     domain_error(stream, -12)-[close/1-domain_error(stream_or_alias, -12),
     close/2-domain_error(stream_or_alias, -12), set_stream/2-domain_error(stream_or_alias, -12),
     seek/4-domain_error(stream_or_alias, -12),
     set_stream_position/2-domain_error(stream_or_alias, -12), is_stream/1-no, wait_for_input/3-yes],
     domain_error(stream, "user_input")-[close/1-domain_error(stream_or_alias, "user_input"),
     close/2-domain_error(stream_or_alias, "user_input"),
     set_stream/2-domain_error(stream_or_alias, "user_input"),
     seek/4-domain_error(stream_or_alias, "user_input"),
     set_stream_position/2-domain_error(stream_or_alias, "user_input"), is_stream/1-no],
     domain_error(stream, f(x))-[close/1-domain_error(stream_or_alias, f(x)),
     close/2-domain_error(stream_or_alias, f(x)), set_stream/2-domain_error(stream_or_alias, f(x)),
     seek/4-domain_error(stream_or_alias, f(x)),
     set_stream_position/2-domain_error(stream_or_alias, f(x)), is_stream/1-no],
     existence_error(stream, [])-[is_stream/1-no], existence_error(stream, s)-[is_stream/1-no]]).
law((member(S, [_, foo, -12, "user_input", f(x), []]), ends(stream_pair(S, _, _), End)), End,
    [instantiation_error, existence_error(stream, foo), type_error(stream_pair, -12),
     type_error(stream_pair, "user_input"), type_error(stream_pair, f(x)),
     existence_error(stream, [])]).
law((input_goals(user_output, Gs), ended(Gs, T)), T, [permission_error(read, stream, user_output)-[]]).
law((output_goals(user_input, Gs), ended(Gs, T)), T, [permission_error(write, stream, user_input)-[]]).

% What is asked for is looked at in this order: the mode, the options, the file.
opens(File, Mode, Options, End) :-
    ends(( open(File, Mode, S, Options), stream_property(S, mode(M)), close(S) ), End0),
    ( End0 == yes -> End = M ; End = End0 ).
law((member(F, [12, none]), member(M, [_, 1, foo, read]), member(Os, [[], [foo], [bom(foo)], foo]),
     opens(F, M, Os, E)), F/M/Os-E,
    [12/_/[]-instantiation_error, 12/_/[foo]-instantiation_error, 12/_/[bom(foo)]-type_error(bool, foo),
     12/_/foo-type_error(list, foo), 12/1/[]-type_error(atom, 1), 12/1/[foo]-type_error(atom, 1),
     12/1/[bom(foo)]-type_error(bool, foo), 12/1/foo-type_error(list, foo),
     12/foo/[]-domain_error(io_mode, foo), 12/foo/[foo]-domain_error(io_mode, foo),
     12/foo/[bom(foo)]-type_error(bool, foo), 12/foo/foo-type_error(list, foo),
     12/read/[]-type_error(string, 12), 12/read/[foo]-type_error(string, 12),
     12/read/[bom(foo)]-type_error(bool, foo), 12/read/foo-type_error(list, foo),
     none/_/[]-instantiation_error, none/_/[foo]-instantiation_error,
     none/_/[bom(foo)]-type_error(bool, foo), none/_/foo-type_error(list, foo),
     none/1/[]-type_error(atom, 1), none/1/[foo]-type_error(atom, 1),
     none/1/[bom(foo)]-type_error(bool, foo), none/1/foo-type_error(list, foo),
     none/foo/[]-domain_error(io_mode, foo), none/foo/[foo]-domain_error(io_mode, foo),
     none/foo/[bom(foo)]-type_error(bool, foo), none/foo/foo-type_error(list, foo),
     none/read/[]-existence_error(source_sink, none),
     none/read/[foo]-existence_error(source_sink, none), none/read/[bom(foo)]-type_error(bool, foo),
     none/read/foo-type_error(list, foo)]).
law((member(F, ['', "", [], [t], `t`, f(x), 'a\0\b', '.']), ends(open(F, read, _), E)), E,
    [existence_error(source_sink, ''), existence_error(source_sink, ""),
     existence_error(source_sink, []), existence_error(source_sink, [t]),
     existence_error(source_sink, [116]), type_error(string, f(x)),
     representation_error(nul_terminated_string('a\0\b')), yes]).
law((put_bytes(there, []), at(there, P), member(M, [read, write, append, update]),
     opens(P, M, [], E)), E, [read, write, append, update]).
law((at(o, P), member(M, ["write", 'WRITE', [], f(x)]), opens(P, M, [], E)), E,
    [type_error(atom, "write"), domain_error(io_mode, 'WRITE'), domain_error(io_mode, []),
     type_error(atom, f(x))]).
law((put_bytes(there, []), at(there, P), open(P, read, foo)), x, raises(uninstantiation_error(foo))).
law(open(there, read, foo, bar), x, raises(type_error(list, bar))).
law(open(there, foo, foo), x, raises(domain_error(io_mode, foo))).
law(open(there, read, _, [type(text)|_]), x, raises(instantiation_error)).
law(open(there, read, _, [type(text)|foo]), x, raises(type_error(list, foo))).

% The options and what they make of the stream.
opened(Mode, Option, Property, End) :-
    put_bytes(there, `abc`), at(there, P),
    ends(( open(P, Mode, S, [Option]),
           ( stream_property(S, Property) -> true ; Property = none ), close(S) ), End0),
    ( End0 == yes -> End = Property ; End = End0 ).
law((member(V, [text, binary, foo, 1, _]), opened(read, type(V), type(_), E)), E,
    [type(text), type(binary), domain_error(stream_option, type(foo)), type_error(atom, 1),
     instantiation_error]).
law((member(V, [eof_code, error, reset, foo, _]), opened(read, eof_action(V), eof_action(_), E)), E,
    [eof_action(eof_code), eof_action(error), eof_action(reset), domain_error(eof_action, foo),
     instantiation_error]).
law((member(V, [full, line, false, true, 1, _]), opened(write, buffer(V), buffer(_), E)), E,
    [buffer(full), buffer(line), buffer(false), domain_error(buffer, true), type_error(atom, 1),
     instantiation_error]).
law((member(V, [posix, dos, detect, foo, _]), member(M, [read, write]),
     opened(M, newline(V), newline(_), E)), M-E,
    [read-newline(posix), write-newline(posix), read-newline(dos), write-newline(dos),
     read-newline(posix), write-domain_error(newline, detect), read-domain_error(newline, foo),
     write-domain_error(newline, foo), read-instantiation_error, write-instantiation_error]).
law((member(V, [true, false, on, foo, _]), opened(read, close_on_abort(V), close_on_abort(_), E)), E,
    [close_on_abort(true), close_on_abort(false), close_on_abort(true), type_error(bool, foo),
     instantiation_error]).
law((member(V, [true, false, foo]), member(M, [read, write]), opened(M, bom(V), bom(_), E)), M-E,
    [read-no, write-bom(true), read-no, write-no, read-type_error(bool, foo),
     write-type_error(bool, foo)]).
law((member(V, [true, false]), opened(read, reposition(V), reposition(_), E)), E,
    [reposition(true), reposition(true)]).
law((member(O, [foo, foo(1), type=binary, wait(true), lock(none), lock(foo), create([read]),
     create(read), create([foo]), locale(foo), 1]), opened(write, O, mode(_), E)), O-E,
    [foo-mode(write), foo(1)-mode(write), (type=binary)-mode(write), wait(true)-mode(write),
     lock(none)-mode(write), lock(foo)-domain_error(lock, foo), create([read])-mode(write),
     create(read)-type_error(list, read), create([foo])-mode(write),
     locale(foo)-existence_error(locale, foo), 1-type_error(option, 1)]).
law((member(V, [utf8, 'UTF-8', 'utf-8', octet, ascii, 'US-ASCII', iso_latin_1, 'ISO-8859-1', utf16le,
     unicode_le, utf16be, unicode_be, wchar_t, text, foo, 'Latin-1', 1, _]),
     opened(read, encoding(V), encoding(_), E)), V-E,
    [utf8-encoding(utf8), 'UTF-8'-encoding(utf8), 'utf-8'-domain_error(encoding, 'utf-8'),
     octet-encoding(octet), ascii-encoding(ascii), 'US-ASCII'-domain_error(encoding, 'US-ASCII'),
     iso_latin_1-encoding(iso_latin_1), 'ISO-8859-1'-encoding(iso_latin_1), utf16le-encoding(utf16le),
     unicode_le-encoding(utf16le), utf16be-encoding(utf16be), unicode_be-encoding(utf16be),
     wchar_t-encoding(wchar_t), text-encoding(text), foo-domain_error(encoding, foo),
     'Latin-1'-domain_error(encoding, 'Latin-1'), 1-type_error(atom, 1), _-instantiation_error]).
law((member(Os, [[type(binary)], [type(binary), encoding(utf8)], [encoding(utf8), type(binary)],
         [type(text), encoding(octet)], [encoding(octet), newline(dos)], [type(text), type(binary)]]),
     put_bytes(there, `abc`), at(there, P),
     ends(( open(P, read, S, Os), stream_property(S, type(T)), stream_property(S, encoding(E)),
            stream_property(S, newline(N)), close(S) ), R)), R/T/E/N,
    [yes/binary/octet/posix, domain_error(encoding, utf8)/_/_/_, domain_error(encoding, utf8)/_/_/_,
     yes/text/octet/posix, yes/text/octet/dos, yes/binary/octet/posix]).

% The option force(true) hides the errors of closing, and nothing else is looked at.
law((member(Os, [[], [force(true)], [force(false)], [foo], [foo(1)], [force], [force=true],
     [force(foo)], [force(_)], [force(true)|_], foo, _]), open_null_stream(S), ends(close(S, Os), E),
     ( is_stream(S) -> R = open, close(S) ; R = closed )), Os-E-R,
    [[]-yes-closed, [force(true)]-yes-closed, [force(false)]-yes-closed, [foo]-yes-closed,
     [foo(1)]-yes-closed, [force]-yes-closed, [force=true]-yes-closed,
     [force(foo)]-type_error(bool, foo)-open, [force(_)]-instantiation_error-open,
     [force(true)|_]-instantiation_error-open, foo-type_error(list, foo)-open,
     _-instantiation_error-open]).
law((open_null_stream(S), close(S), member(Os, [[], [force(true)], [force(foo)], foo, _]),
     ends(close(S, Os), E)), E,
    [existence_error(stream, s), yes, type_error(bool, foo), type_error(list, foo),
     instantiation_error]).
law((open_null_stream(S), close(S), close(S, [force(true)])), x, [x]).

% set_stream/2: what each attribute takes and what the stream says afterwards. A stream
% that is read ignores what is about writing, and the other way round.
sets(Kind, Attribute, End) :-
    ( Kind == null -> open_null_stream(S)
    ; Kind == written -> at(o, P), open(P, write, S)
    ; source(Kind, S)
    ),
    ends(set_stream(S, Attribute), End0),
    (   End0 == yes, callable(Attribute), functor(Attribute, N, 1), functor(Q, N, 1)
    ->  ( stream_property(S, Q) -> arg(1, Q, End) ; End = none )
    ;   End = End0
    ),
    close(S).
law((member(A, [foo, foo(1), 1, _, buffer(full, 1), mode(read), file_no(1), position(1)]),
     sets(text, A, E)), E,
    [type_error(stream_attribute, foo), domain_error(stream_attribute, foo(1)),
     type_error(stream_attribute, 1), instantiation_error,
     type_error(stream_attribute, buffer(full, 1)), domain_error(stream_attribute, mode(read)),
     domain_error(stream_attribute, file_no(1)), domain_error(stream_attribute, position(1))]).
law((member(V, [eof_code, error, reset, foo, 1]), member(K, [text, written, null]),
     sets(K, eof_action(V), E)), V/K-E,
    [eof_code/text-eof_code, eof_code/written-eof_code, eof_code/null-eof_code, error/text-error,
     error/written-eof_code, error/null-eof_code, reset/text-reset, reset/written-eof_code,
     reset/null-eof_code, foo/text-domain_error(eof_action, foo), foo/written-eof_code,
     foo/null-eof_code, 1/text-type_error(atom, 1), 1/written-eof_code, 1/null-eof_code]).
law((member(V, [1, 0.5, 0, -1, infinite, foo, _]), member(K, [text, written]),
     sets(K, timeout(V), E)), V/K-E,
    [1/text-1.0, 1/written-1.0, 0.5/text-0.5, 0.5/written-0.5, 0/text-0.0, 0/written-0.0, -1/text-0.0,
     -1/written-0.0, infinite/text-infinite, infinite/written-infinite, foo/text-type_error(float, foo),
     foo/written-type_error(float, foo), _/text-instantiation_error, _/written-instantiation_error]).
law((member(V, [full, line, false, true]), member(K, [text, written]), sets(K, buffer(V), E)), V/K-E,
    [full/text-full, full/written-full, line/text-line, line/written-line, false/text-false,
     false/written-false, true/text-domain_error(buffer, true),
     true/written-domain_error(buffer, true)]).
law((member(V, [100, 0, -1, a]), sets(text, buffer_size(V), E)), V-E,
    [100-100, 0-domain_error(not_less_than_one, 0), -1-domain_error(not_less_than_one, -1),
     a-type_error(integer, a)]).
law((member(V, [error, ignore, foo]), member(K, [text, written]), sets(K, write_errors(V), E)), V/K-E,
    [error/text-error, error/written-error, ignore/text-error, ignore/written-ignore, foo/text-error,
     foo/written-domain_error(write_errors, foo)]).
law((member(V, [prolog, xml, unicode, error, foo]), sets(written, representation_errors(V), E)), V-E,
    [prolog-prolog, xml-xml, unicode-unicode, error-error,
     foo-domain_error(representation_errors, foo)]).
law((member(V, [error, ignore, warning, foo, 1]), member(K, [text, written]),
     sets(K, encoding_errors(V), E)), V/K-E,
    [error/text-error, error/written-none, ignore/text-domain_error(encoding_errors, ignore),
     ignore/written-none, warning/text-warning, warning/written-none,
     foo/text-domain_error(encoding_errors, foo), foo/written-none, 1/text-type_error(atom, 1),
     1/written-none]).
law((member(V, [accept, reject, error, foo, 1]), sets(text, unicode_atoms(V), E)), V-E,
    [accept-accept, reject-reject, error-error, foo-domain_error(unicode_atoms, foo),
     1-type_error(atom, 1)]).
law((member(V, [posix, dos, detect, foo]), member(K, [text, null]), sets(K, newline(V), E)), V/K-E,
    [posix/text-posix, posix/null-posix, dos/text-dos, dos/null-dos, detect/text-posix,
     detect/null-domain_error(newline, detect), foo/text-domain_error(newline, foo),
     foo/null-domain_error(newline, foo)]).
law((member(V, [true, false, foo]), member(K, [text, string]), sets(K, close_on_exec(V), E)), V/K-E,
    [true/text-true, true/string-permission_error(close_on_exec, stream, s), false/text-false,
     false/string-permission_error(close_on_exec, stream, s), foo/text-type_error(bool, foo),
     foo/string-type_error(bool, foo)]).
law((member(V, [true, false, foo]), sets(text, close_on_abort(V), E)), V-E,
    [true-true, false-false, foo-type_error(bool, foo)]).
law((member(V, [true, false, 1, foo]), sets(text, tty(V), E)), V-E,
    [true-true, false-none, 1-true, foo-type_error(bool, foo)]).
law((member(V, [true, false, foo]), sets(text, record_position(V), E)), V-E,
    [true-none, false-none, foo-type_error(bool, foo)]).
law((member(V, [text, binary, foo]), sets(text, type(V), E)), V-E,
    [text-text, binary-binary, foo-domain_error(type, foo)]).
law((member(V, [utf8, 'UTF-8', octet, foo, 1]), sets(text, encoding(V), E)), V-E,
    [utf8-utf8, 'UTF-8'-utf8, octet-octet, foo-domain_error(encoding, foo), 1-type_error(atom, 1)]).
law((member(V, [a, "b", 1, f(x), _]), sets(text, file_name(V), E)), V-E,
    [a-a, "b"-b, 1-type_error(string, 1), f(x)-type_error(string, f(x)), _-instantiation_error]).
law((source(text, S), set_stream(S, line_position(7)), line_position(S, P), get_char(S, _),
     line_position(S, Q), ends(set_stream(S, line_position(a)), E), close(S)), P-Q-E,
    [7-8-type_error(integer, a)]).
% The type is that of the text, too.
law((source(text, S), set_stream(S, type(binary)), stream_property(S, encoding(E)), get_byte(S, B),
     set_stream(S, type(text)), stream_property(S, encoding(F)), get_char(S, C), close(S)), E-B-F-C,
    [octet-104-utf8-e]).

% What a stream says of itself.
says(S, Names) :-
    findall(N, ( stream_property(S, P), functor(P, N, _) ), Ns0), sort(Ns0, Ns1),
    subtract(Ns1, [buffer, buffer_size, locale, position], Names).
law((source(text, S), says(S, Ns), close(S)), Ns,
    [[close_on_abort, close_on_exec, encoding, encoding_errors, end_of_stream, eof_action, error,
     file_name, file_no, input, mode, newline, nlink, reposition, representation_errors, timeout, type,
     unicode_atoms, write_errors]]).
law((source(string, S), says(S, Ns), close(S)), Ns,
    [[close_on_abort, encoding, encoding_errors, end_of_stream, eof_action, error, input, mode, newline,
     reposition, representation_errors, timeout, type, unicode_atoms, write_errors]]).
law((at(o, P), open(P, write, S), says(S, Ns), close(S)), Ns,
    [[close_on_abort, close_on_exec, encoding, eof_action, error, file_name, file_no, mode, newline,
     nlink, output, reposition, representation_errors, timeout, type, unicode_atoms, write_errors]]).
law((open_null_stream(S), says(S, Ns), close(S)), Ns,
    [[close_on_abort, encoding, eof_action, error, mode, newline, output, reposition,
     representation_errors, timeout, type, unicode_atoms, write_errors]]).
law((source(text, S), source(binary, T), says(S, Ns), says(T, Ns), close(S), close(T)), x, [x]).
law((source(text, S), close(S), member(P, [mode(_), _, foo, 1, alias(_)]),
     ends(stream_property(S, P), E)), E,
    [existence_error(stream, s), existence_error(stream, s), no, no, existence_error(stream, s)]).
law((member(P, [foo, foo(_), 1, mode(1), mode(write), input, output]), source(text, S),
     ends(stream_property(S, P), E), close(S)), P-E,
    [foo-no, foo(_)-no, 1-no, mode(1)-no, mode(write)-no, input-yes, output-no]).
law((member(P, [foo, foo(_), 1, mode(1)]), ends(stream_property(_, P), E)), P-E,
    [foo-no, foo(_)-no, 1-no, mode(1)-no]).
law((member(A, [user_input, user_output, user_error]),
     member(P, [mode(_), file_no(_), type(_), eof_action(_), buffer(_)]), stream_property(A, P)), A-P,
    [user_input-mode(read), user_input-file_no(0), user_input-type(text), user_input-eof_action(reset),
     user_input-buffer(line), user_output-mode(write), user_output-file_no(1), user_output-type(text),
     user_output-eof_action(eof_code), user_output-buffer(line), user_error-mode(write),
     user_error-file_no(2), user_error-type(text), user_error-eof_action(eof_code),
     user_error-buffer(false)]).

% Lines, columns, characters and bytes after each step.
where(S, L/C/N/B) :- line_count(S, L), line_position(S, C), character_count(S, N), byte_count(S, B).
law((at(o, P), open(P, write, S, [encoding(utf8)]), findall(W,
     ( member(T, ["ab", "\n", "\tx", "\u0159", "\r", "a\b", "\b\b", "z\nq"]), write(S, T),
     where(S, W) ), Ws), close(S)), Ws,
    [[1/2/2/2, 2/0/3/3, 2/9/5/5, 2/10/6/7, 2/0/7/8, 2/0/9/10, 2/0/11/12, 3/1/14/15]]).
law((put_bytes(steps, `a\tb\r\nc\bd\n`), at(steps, P), open(P, read, S), findall(C-W, ( repeat,
     get_char(S, C), where(S, W), ( C == end_of_file -> ! ; true ) ), Ws), close(S)), Ws,
    [[a-1/1/1/1, '\t'-1/8/2/2, b-1/9/3/3, '\r'-1/0/4/4, '\n'-2/0/5/5, c-2/1/6/6, '\b'-2/0/7/7,
     d-2/1/8/8, '\n'-3/0/9/9, end_of_file-3/0/9/9]]).
law((open_string("a\u0159\U0001F600b", S),
     findall(W, ( between(1, 4, _), get_char(S, _), where(S, W) ), Ws), close(S)), Ws,
    [[1/1/1/1, 1/2/2/3, 1/4/3/7, 1/5/4/8]]).
% Appending counts from the start, and what is written goes to the end.
law((put_bytes(ap, `ab\ncd`), at(ap, P), open(P, append, S), where(S, W0), write(S, xy), where(S, W1),
     ends(seek(S, 0, bof, N), E), write(S, zz), where(S, W2), close(S), bytes_of(ap, Bs),
     atom_codes(T, Bs)), W0-W1-E-N-W2-T, [1/0/0/0-1/2/2/2-yes-0-1/4/2/2-'ab\ncdxyzz']).
law((put_bytes(up, `ab\ncd`), at(up, P), open(P, update, S), where(S, W0), write(S, xy), where(S, W1),
     seek(S, 0, eof, N), write(S, zz), where(S, W2), close(S), bytes_of(up, Bs), atom_codes(T, Bs)),
    W0-W1-N-W2-T, [1/0/0/0-1/2/2/2-5-1/4/7/7-'xy\ncdzz']).
% Without positions there is none to ask for.
law((source(text, S), get_char(S, _), set_stream(S, record_position(false)), get_char(S, _),
     member(G, [line_count(S, _), line_position(S, _), character_count(S, _), byte_count(S, _),
         stream_property(S, position(_)), set_stream(S, record_position(true)), line_count(S, _)]),
     ends(G, E), functor(G, N, _)), N-E,
    [line_count-permission_error(property, position, s),
     line_position-permission_error(property, position, s),
     character_count-permission_error(property, position, s),
     byte_count-permission_error(property, position, s), stream_property-no, set_stream-yes,
     line_count-yes]).

% The order of the checks: the method, the offset, the stream.
seeks(Kind, Offset, Method, End) :-
    source(Kind, S), ends(seek(S, Offset, Method, N), End0), ( End0 == yes -> End = N ; End = End0 ),
    close(S).
law((member(O, [a, _, 1.5, 0]), member(M, [foo, 1, _, bof]), seeks(text, O, M, E)), O/M-E,
    [a/foo-domain_error(seek_method, foo), a/1-type_error(atom, 1), a/_-instantiation_error,
     a/bof-domain_error(integer, a), _/foo-domain_error(seek_method, foo), _/1-type_error(atom, 1),
     _/_-instantiation_error, _/bof-instantiation_error, 1.5/foo-domain_error(seek_method, foo),
     1.5/1-type_error(atom, 1), 1.5/_-instantiation_error, 1.5/bof-domain_error(integer, 1.5),
     0/foo-domain_error(seek_method, foo), 0/1-type_error(atom, 1), 0/_-instantiation_error, 0/bof-0]).
law((member(O-M, [0-bof, 3-bof, 0-eof, -2-eof, 1-eof, 1-current, 0-current, 100-bof, -1-bof]),
     member(K, [text, string]), seeks(K, O, M, E)), O/M/K-E,
    [0/bof/text-0, 0/bof/string-0, 3/bof/text-3, 3/bof/string-3, 0/eof/text-5, 0/eof/string-5,
     -2/eof/text-3, -2/eof/string-domain_error(position, -2), 1/eof/text-6, 1/eof/string-4,
     1/current/text-1, 1/current/string-1, 0/current/text-0, 0/current/string-0, 100/bof/text-100,
     100/bof/string-domain_error(position, 100), -1/bof/text-domain_error(position, -1),
     -1/bof/string-domain_error(position, -1)]).
law((source(text, S), get_char(S, _), seek(S, 2, current, N), get_char(S, C), seek(S, -1, eof, M),
     get_char(S, D), close(S)), N/C/M/D, [3/l/4/o]).
law((source(text, S), close(S), member(G, [seek(S, 0, foo, _), seek(S, a, bof, _), seek(S, 0, bof, _)]),
     ends(G, E)), E,
    [domain_error(seek_method, foo), domain_error(integer, a), existence_error(stream, s)]).
% An offset counts in units of the encoding, and nothing else than its start is a place.
law((put_bytes(units, [0'a, 0, 0'b, 0, 0'c, 0, 0'd, 0]), at(units, P),
     member(E, [utf16le, utf16be, utf8]), open(P, read, S, [encoding(E), bom(false)]),
     seek(S, 1, bof, N), get_code(S, C), byte_count(S, B), close(S)), E/N/C/B,
    [utf16le/1/98/4, utf16be/1/25088/4, utf8/1/0/2]).

% A position can be set again, and what is no position is an error.
law((source(text, S), get_char(S, _), stream_property(S, position(P)), get_char(S, A), get_char(S, B),
     set_stream_position(S, P), get_char(S, C), where(S, W), close(S)), A/B/C/W, [e/l/e/(1/2/2/2)]).
law((member(P, [_, foo, 1, '$stream_position'(0, 1, 0, 0), '$stream_position'(3, 1, 3, 3),
         '$stream_position'(a, 1, 0, 0), '$stream_position'(_, 1, 0, 0),
         '$stream_position'(0, 1, 0), '$stream_position'(0, 0, 0, 0)]), member(K, [text, string]),
     source(K, S), ends(set_stream_position(S, P), E), where(S, W), close(S)), K-E-W,
    [text-instantiation_error-1/0/0/0, string-instantiation_error-1/0/0/0,
     text-domain_error(stream_position, foo)-1/0/0/0, string-domain_error(stream_position, foo)-1/0/0/0,
     text-domain_error(stream_position, 1)-1/0/0/0, string-domain_error(stream_position, 1)-1/0/0/0,
     text-yes-1/0/0/0, string-yes-1/0/0/0, text-yes-1/3/3/3, string-yes-1/3/3/3,
     text-domain_error(stream_position, '$stream_position'(a, 1, 0, 0))-1/0/0/0,
     string-domain_error(stream_position, '$stream_position'(a, 1, 0, 0))-1/0/0/0,
     text-domain_error(stream_position, '$stream_position'(_, 1, 0, 0))-1/0/0/0,
     string-domain_error(stream_position, '$stream_position'(_, 1, 0, 0))-1/0/0/0,
     text-domain_error(stream_position, '$stream_position'(0, 1, 0))-1/0/0/0,
     string-domain_error(stream_position, '$stream_position'(0, 1, 0))-1/0/0/0, text-yes-0/0/0/0,
     string-yes-0/0/0/0]).
law((source(text, S), set_stream_position(S, '$stream_position'(1000, 1, 0, 1000)), where(S, W),
     get_char(S, C), close(S)), W/C, [1/0/1000/1000/end_of_file]).
law((at(o, F), open(F, write, S), write(S, abc), member(P, ['$stream_position'(1, 1, 1, 1), foo]),
     ends(set_stream_position(S, P), E), where(S, W)), E-W,
    [yes-1/1/1/1, domain_error(stream_position, foo)-1/1/1/1]).
law((open_null_stream(S), write(S, abc),
     ends(set_stream_position(S, '$stream_position'(0, 1, 0, 0)), E), where(S, W),
     ends(seek(S, 0, bof, _), F), close(S)), E-W-F, [yes-1/0/0/0-yes]).
law((source(text, S), stream_property(S, position(P)), stream_position_data(line_count, P, L),
     stream_position_data(byte_count, P, B), close(S)), L-B, [1-0]).

% The end of a stream: what end_of_stream(_) says before and after each step, for each way
% to treat the end. A stream that starts again after its end is never past it.
at_end(S, X) :- ( stream_property(S, end_of_stream(X)) -> true ; X = none ).
law((put_bytes(empty_position, []), at(empty_position, P),
     setup_call_cleanup(open(P, read, S),
         (at_end(S, A), stream_property(S, position(Pos)), set_stream_position(S, Pos),
          read(S, X), at_end(S, B), read(S, Y), at_end(S, C)), close(S))),
    [A,X,B,Y,C], [[not,end_of_file,at,end_of_file,past]]).
law((put_bytes(empty_peek, []), at(empty_peek, P),
     setup_call_cleanup(open(P, read, S),
         (at_end_of_stream(S), at_end(S, A), stream_property(S, position(Pos)),
          set_stream_position(S, Pos), at_end(S, B), at_end_of_stream(S), at_end(S, C),
          read(S, X), at_end(S, D)), close(S))),
    [A,B,C,X,D], [[at,not,at,end_of_file,past]]).
steps(Kind, Action, Name, Steps) :-
    source(Kind, S), set_stream(S, eof_action(Action)),
    ( Kind == empty -> true ; read_string(S, _, _) ), at_end(S, First),
    findall(R/X, ( between(1, 3, _), step(Name, S, R), at_end(S, X) ), Rest), Steps = [First|Rest],
    close(S).
step(at_end_of_stream, S, E) :- !, ends(at_end_of_stream(S), E).
step(read_string, S, R) :- !, ends(read_string(S, 3, X), E), ( E == yes -> R = X ; R = E ).
step(Name, S, R) :- G =.. [Name, S, X], ends(G, E), ( E == yes -> R = X ; R = E ).
law((member(K, [text, empty, string]), member(A, [error, eof_code, reset]),
     steps(K, A, get_char, L)), K/A-L,
    [text/error-[at, permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past],
     text/eof_code-[at, end_of_file/past, end_of_file/past, end_of_file/past],
     text/reset-[not, end_of_file/not, end_of_file/not, end_of_file/not], empty/error-[not,
     end_of_file/at, permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past],
     empty/eof_code-[not, end_of_file/at, end_of_file/past, end_of_file/past],
     empty/reset-[not, end_of_file/not, end_of_file/not, end_of_file/not], string/error-[at,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past],
     string/eof_code-[at, end_of_file/past, end_of_file/past, end_of_file/past],
     string/reset-[not, end_of_file/not, end_of_file/not, end_of_file/not]]).
law((member(A, [error, eof_code, reset]),
     member(N, [peek_char, get_code, read, at_end_of_stream, read_string]),
     steps(text, A, N, L)), A/N-L,
    [error/peek_char-[at, end_of_file/at, end_of_file/at, end_of_file/at], error/get_code-[at,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past], error/read-[at,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past],
     error/at_end_of_stream-[at, yes/at, yes/at, yes/at], error/read_string-[at,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past,
     permission_error(input, past_end_of_stream, s)/past],
     eof_code/peek_char-[at, end_of_file/at, end_of_file/at, end_of_file/at],
     eof_code/get_code-[at, -1/past, -1/past, -1/past],
     eof_code/read-[at, end_of_file/past, end_of_file/past, end_of_file/past],
     eof_code/at_end_of_stream-[at, yes/at, yes/at, yes/at],
     eof_code/read_string-[at, ""/past, ""/past, ""/past],
     reset/peek_char-[not, end_of_file/not, end_of_file/not, end_of_file/not],
     reset/get_code-[not, -1/not, -1/not, -1/not],
     reset/read-[not, end_of_file/not, end_of_file/not, end_of_file/not],
     reset/at_end_of_stream-[not, yes/not, yes/not, yes/not],
     reset/read_string-[not, ""/not, ""/not, ""/not]]).
law((member(A, [error, eof_code, reset]), steps(empty, A, at_end_of_stream, L)), A-L,
    [error-[not, yes/at, yes/at, yes/at], eof_code-[not, yes/at, yes/at, yes/at],
     reset-[not, yes/not, yes/not, yes/not]]).
law((source(binary, S), read_string(S, _, _), at_end(S, X), get_byte(S, B), at_end(S, Y),
     close(S)), X/B/Y, [at/ -1/past]).

% Text that is taken in pieces, and what is waiting already.
law((member(N, [_, 0, 3, 100, -1, a, 1.5]), member(K, [text, string, empty]), source(K, S),
     ends(read_string(S, N, X), E), character_count(S, C), close(S)), K-N/E/X/C,
    [text-5/yes/"hello"/5, string-5/yes/"hello"/5, empty-0/yes/""/0, text-0/yes/""/0, string-0/yes/""/0,
     empty-0/yes/""/0, text-3/yes/"hel"/3, string-3/yes/"hel"/3, empty-3/yes/""/0,
     text-100/yes/"hello"/5, string-100/yes/"hello"/5, empty-100/yes/""/0,
     text- -1/domain_error(not_less_than_zero, -1)/_/0,
     string- -1/domain_error(not_less_than_zero, -1)/_/0,
     empty- -1/domain_error(not_less_than_zero, -1)/_/0, text-a/type_error(integer, a)/_/0,
     string-a/type_error(integer, a)/_/0, empty-a/type_error(integer, a)/_/0,
     text-1.5/type_error(integer, 1.5)/_/0, string-1.5/type_error(integer, 1.5)/_/0,
     empty-1.5/type_error(integer, 1.5)/_/0]).
law((member(N, [0, 3, 100, -1, a, _]), source(text, S), ends(peek_string(S, N, X), E),
     character_count(S, C), close(S)), N/E/X/C,
    [0/yes/""/0, 3/yes/"hel"/0, 100/yes/"hello"/0, -1/domain_error(not_less_than_zero, -1)/_/0,
     a/type_error(integer, a)/_/0, _/instantiation_error/_/0]).
law((member(Ends-Pad, ["l"-"", ""-"", "\n"-"h", "xl"-"he", [0'l]-"", [l]-"", l-h]), source(text, S),
     read_string(S, Ends, Pad, E, X), close(S)), E/X,
    [108/"he", -1/"hello", -1/"ello", 108/"", 108/"he", 108/"he", 108/"e"]).
law((member(Ends, [_, 12, 1.5, f(x), [foo], [a|_]]), source(text, S),
     ends(read_string(S, Ends, "", _, _), E), close(S)), E,
    [instantiation_error, type_error(string, 12), type_error(string, 1.5), type_error(string, f(x)),
     type_error(character_code, foo), instantiation_error]).
law((source(text, S), peek_char(S, _), read_pending_codes(S, A, T), T = [],
     read_pending_chars(S, B, []), close(S)), A/B, [[104, 101, 108, 108, 111]/[]]).
law((source(text, S), peek_char(S, _), read_pending_chars(S, A, [x]), close(S)), A,
    [[h, e, l, l, o, x]]).
law((source(string, S), read_pending_codes(S, A, []), get_char(S, C), close(S)), A/C, [[]/h]).
law((member(K, [text, binary]), source(K, S), read_pending_codes(S, A, []), fill_buffer(S),
     read_pending_codes(S, B, []), close(S)), K-A/B,
    [text-[104, 101, 108, 108, 111]/[], binary-[]/[104, 101, 108, 108, 111]]).
law((member(K, [text, string]), member(N, [0, 3, 100, -1, a, _]), source(K, S), at(o, P),
     open(P, write, O), ends(copy_stream_data(S, O, N), E), close(O), character_count(S, C), close(S),
     bytes_of(o, Bs), atom_codes(T, Bs)), K/N/E/C/T,
    [text/0/yes/0/'', text/3/yes/3/hel, text/100/yes/5/hello, text/ -1/yes/0/'',
     text/a/type_error(integer, a)/0/'', text/_/instantiation_error/0/'', string/0/yes/0/'',
     string/3/yes/3/hel, string/100/yes/5/hello, string/ -1/yes/0/'',
     string/a/type_error(integer, a)/0/'', string/_/instantiation_error/0/'']).
% What cannot be written ends the copy there.
law((open_string("a\u0159b", S), at(o, P), open(P, write, O, [encoding(iso_latin_1)]),
     ends(copy_stream_data(S, O), E), character_count(S, C), close(O, [force(true)]), close(S),
     bytes_of(o, Bs)), E/C/Bs, [io_error(write, s)/2/[97]]).
law((member(T, [a, "a", "", 12, 1.5, _, [], [a], [0'a], [0'a|_], f(x), 'a\0\b']),
     ends(( open_string(T, S), read_string(S, _, X), close(S) ), E)), E/X,
    [yes/"a", yes/"a", yes/"", type_error(string, 12)/_, type_error(string, 1.5)/_,
     instantiation_error/_, yes/"", yes/"a", yes/"a", instantiation_error/_, type_error(string, f(x))/_,
     yes/"a\0\b"]).

% Bytes and characters.
written(Encoding, Newline, Text, End/Bytes) :-
    at(o, P), open(P, write, S, [encoding(Encoding), newline(Newline)]), ends(write(S, Text), End),
    close(S, [force(true)]), bytes_of(o, Bytes).
law((member(E, [utf8, iso_latin_1, ascii, octet, utf16le, utf16be, wchar_t]),
     written(E, posix, "a\u00E9b", R)), E-R,
    [utf8-yes/[97, 195, 169, 98], iso_latin_1-yes/[97, 233, 98], ascii-io_error(write, s)/[97],
     octet-yes/[97, 233, 98], utf16le-yes/[97, 0, 233, 0, 98, 0], utf16be-yes/[0, 97, 0, 233, 0, 98],
     wchar_t-yes/[97, 0, 0, 0, 233, 0, 0, 0, 98, 0, 0, 0]]).
law((member(E, [utf8, iso_latin_1, ascii, utf16be]), written(E, posix, "a\U0001F600b", R)), E-R,
    [utf8-yes/[97, 240, 159, 152, 128, 98], iso_latin_1-io_error(write, s)/[97],
     ascii-io_error(write, s)/[97], utf16be-yes/[0, 97, 216, 61, 222, 0, 0, 98]]).
law((member(E, [utf8, utf16le]), member(T, ["a\nb", "a\r\nb", "\n"]), written(E, dos, T, R)), E-R,
    [utf8-yes/[97, 13, 10, 98], utf8-yes/[97, 13, 10, 98], utf8-yes/[13, 10],
     utf16le-yes/[97, 0, 13, 0, 10, 0, 98, 0], utf16le-yes/[97, 0, 13, 0, 10, 0, 98, 0],
     utf16le-yes/[13, 0, 10, 0]]).
law((at(o, P), open(P, write, S, [newline(dos)]), write(S, "a\nb\r\nc\r"), put_char(S, '\n'),
     where(S, W), close(S), bytes_of(o, Bs)), W/Bs, [4/0/9/9/[97, 13, 10, 98, 13, 10, 99, 13, 10]]).
law((member(N, [posix, dos, detect]), put_bytes(lines, `a\r\nb\rc\r\r\nd\n\r.`), at(lines, P),
     open(P, read, S, [newline(N)]), findall(C/L/K/B, ( repeat, get_code(S, C), where(S, L/K/_/B),
     ( C == -1 -> ! ; true ) ), Cs), close(S)), N-Cs,
    [posix-[97/1/1/1, 13/1/0/2, 10/2/0/3, 98/2/1/4, 13/2/0/5, 99/2/1/6, 13/2/0/7, 13/2/0/8, 10/3/0/9,
     100/3/1/10, 10/4/0/11, 13/4/0/12, 46/4/1/13, -1/4/1/13], dos-[97/1/1/1, 10/2/0/3, 98/2/1/4,
     99/2/2/6, 10/3/0/9, 100/3/1/10, 10/4/0/11, 46/4/1/13, -1/4/1/13], detect-[97/1/1/1, 10/2/0/3,
     98/2/1/4, 99/2/2/6, 10/3/0/9, 100/3/1/10, 10/4/0/11, 46/4/1/13, -1/4/1/13]]).
% How a character is written that the encoding lacks.
law((member(M, [prolog, xml, unicode, error]), at(o, P), open(P, write, S, [encoding(ascii)]),
     set_stream(S, representation_errors(M)), ends(write(S, "a\u20ACb\U0001F600c"), E),
     line_position(S, L), close(S, [force(true)]), bytes_of(o, Bs), atom_codes(T, Bs)), M/E/L/T,
    [prolog/yes/21/'a\\x20AC\\b\\x1F600\\c', xml/yes/22/'a&#8364;b&#128512;c',
     unicode/yes/22/'a\\u20ACb\\U0001F600c', error/io_error(write, s)/1/a]).
% The mark at the start of a file says how it is encoded. Another encoding that is asked
% for wins, as does an encoding that is asked for a mark.
law((member(Bs-Os, [[0xef, 0xbb, 0xbf, 0'a]-[], [0xff, 0xfe, 0'a, 0]-[], [0xfe, 0xff, 0, 0'a]-[],
     [0xef, 0xbb, 0xbf, 0'a]-[bom(false)], [0xef, 0xbb, 0xbf, 0'a]-[encoding(iso_latin_1)],
     [0xff, 0xfe, 0'a, 0]-[encoding(ascii)], [0xff, 0xfe, 0'a, 0]-[encoding(ascii), bom(true)],
     [0xef, 0xbb, 0xbf, 0'a]-[encoding(utf16le)], [0'a]-[bom(true)], []-[]]), put_bytes(raw, Bs),
     at(raw, P), open(P, read, S, Os), stream_property(S, encoding(E)),
     ( stream_property(S, bom(B)) -> true ; B = none ), stream_property(S, position(Pos)),
     get_code(S, C), stream_position_data(byte_count, Pos, N), close(S)), E/B/N/C,
    [utf8/true/3/97, utf16le/true/2/97, utf16be/true/2/97, utf8/none/0/65279, iso_latin_1/none/0/239,
     ascii/none/0/255, ascii/none/0/255, utf8/true/3/97, utf8/none/0/97, utf8/none/0/ -1]).
law((member(E, [utf8, utf16le, utf16be, wchar_t]), at(o, P),
     open(P, write, S, [bom(true), encoding(E)]), where(S, W0), write(S, a), where(S, W1), close(S),
     bytes_of(o, Bs)), E/W0/W1/Bs,
    [utf8/(1/0/1/3)/(1/1/2/4)/[239, 187, 191, 97], utf16le/(1/0/1/2)/(1/1/2/4)/[255, 254, 97, 0],
     utf16be/(1/0/1/2)/(1/1/2/4)/[254, 255, 0, 97], wchar_t/(1/0/0/0)/(1/1/1/4)/[97, 0, 0, 0]]).
% Bytes that are no character become U+FFFD. With encoding_errors(error) they are an error,
% and reading goes on behind them.
units(utf8, [0xc3]). units(utf8, [0xc0, 0x80]). units(utf8, [0xc0, 0x41]). units(utf8, [0xe2, 0x82]).
units(utf8, [0xe2, 0x82, 0x41]). units(utf8, [0xed, 0xa0, 0x80]). units(utf8, [0xf0, 0x80, 0x80, 0x80]).
units(utf8, [0xf4, 0x90, 0x80, 0x80]). units(utf8, [0xf8, 0x88, 0x80, 0x80, 0x80]). units(utf8, [0xff]).
units(utf8, [0x80, 0x80]). units(utf8, [0xf0, 0x9f, 0x98, 0x28]). units(utf8, [0xef, 0xbf, 0xbd]).
units(utf16le, [0x00, 0xdc]). units(utf16le, [0x00, 0xd8]). units(utf16le, [0x00, 0xd8, 0x00, 0xd8]).
units(utf16be, [0xff, 0xfe]). units(ascii, [0x80]). units(ascii, [0xff]).
after(utf8, `z`). after(ascii, `z`). after(utf16le, [0'z, 0]). after(utf16be, [0, 0'z]).
characters(E, Bytes, Mode, Cs) :-
    put_bytes(raw, Bytes), at(raw, P), open(P, read, S, [encoding(E), bom(false)]),
    set_stream(S, encoding_errors(Mode)),
    findall(R, ( repeat, ends(get_code(S, C), E1), ( E1 == yes -> R = C ; E1 =.. [R|_] ),
                 ( C == -1 -> ! ; true ) ), Cs),
    close(S).
law((units(E, Bs), after(E, Rest), append(Bs, Rest, All), characters(E, All, warning, Cs)), Bs-Cs,
    [[195]-[65533, 122, -1], [192, 128]-[65533, 122, -1], [192, 65]-[65533, 65, 122, -1],
     [226, 130]-[65533, 122, -1], [226, 130, 65]-[65533, 65, 122, -1], [237, 160, 128]-[65533, 122, -1],
     [240, 128, 128, 128]-[65533, 122, -1], [244, 144, 128, 128]-[65533, 122, -1],
     [248, 136, 128, 128, 128]-[65533, 65533, 65533, 65533, 65533, 122, -1], [255]-[65533, 122, -1],
     [128, 128]-[65533, 65533, 122, -1], [240, 159, 152, 40]-[65533, 40, 122, -1],
     [239, 191, 189]-[65533, 122, -1], [0, 220]-[65533, 122, -1], [0, 216]-[65533, -1],
     [0, 216, 0, 216]-[65533, 122, -1], [255, 254]-[65534, 122, -1], [128]-[128, 122, -1],
     [255]-[255, 122, -1]]).
law((units(E, Bs), after(E, Rest), append(Bs, Rest, All), characters(E, All, error, Cs)), Bs-Cs,
    [[195]-[syntax_error, 122, -1], [192, 128]-[syntax_error, 122, -1],
     [192, 65]-[syntax_error, 65, 122, -1], [226, 130]-[syntax_error, 122, -1],
     [226, 130, 65]-[syntax_error, 65, 122, -1], [237, 160, 128]-[syntax_error, 122, -1],
     [240, 128, 128, 128]-[syntax_error, 122, -1], [244, 144, 128, 128]-[syntax_error, 122, -1],
     [248, 136, 128, 128, 128]-[syntax_error, syntax_error, syntax_error, syntax_error, syntax_error,
     122, -1], [255]-[syntax_error, 122, -1], [128, 128]-[syntax_error, syntax_error, 122, -1],
     [240, 159, 152, 40]-[syntax_error, 40, 122, -1], [239, 191, 189]-[65533, 122, -1],
     [0, 220]-[syntax_error, 122, -1], [0, 216]-[syntax_error, -1],
     [0, 216, 0, 216]-[syntax_error, 122, -1], [255, 254]-[65534, 122, -1],
     [128]-[syntax_error, 122, -1], [255]-[syntax_error, 122, -1]]).
law((put_bytes(bad, [0'a, 0xff, 0'b]), at(bad, P), open(P, read, S),
     set_stream(S, encoding_errors(error)), member(G, [peek_char(S, X), get_char(S, X), peek_char(S, X),
     peek_char(S, X), get_char(S, X), get_char(S, X)]), ends(G, E)), E/X,
    [yes/a, yes/a, yes/�, yes/�, syntax_error(encoding('Illegal UTF-8 start'))/_, yes/b]).
law((put_bytes(bad, [0'a, 0xff, 0'., 0' , 0'b]), at(bad, P), open(P, read, S),
     set_stream(S, encoding_errors(error)), member(G, [read(S, X), read_string(S, _, X)]),
     ends(G, E)), E/X, [syntax_error(operator_expected)/_, yes/" b"]).

% Names of streams. What user_output and its kin name can be another stream, and is the
% old one again when that is closed.
law((at(o, P), open(P, write, S), set_stream(S, alias(user_output)), write(user_output, a),
     current_output(C), ( C == S -> Q = new ; Q = old ), findall(A, stream_property(S, alias(A)), As),
     stream_property(T, alias(user_output)), ( T == S -> R = new ; R = old ), close(S),
     stream_property(U, alias(user_output)), stream_property(U, file_no(N)),
     bytes_of(o, Bs)), As/Q/R/N/Bs, [[user_output]/old/new/1/[97]]).
law((at(o, P), open(P, write, S), set_stream(S, alias(user_error)), write(user_error, a), close(S),
     bytes_of(o, Bs), stream_property(user_error, file_no(N))), Bs/N, [[97]/2]).
law((source(text, S), set_stream(S, alias(user_input)), get_char(user_input, C), get_char(D), close(S),
     stream_property(user_input, file_no(N))), C/D/N, [h/end_of_file/0]).
law((at(o, P), open(P, write, S), set_stream(S, alias(foo)), set_stream(S, alias(bar)), write(foo, a),
     write(bar, b), findall(A, ( member(A, [foo, bar, baz]), stream_property(S, alias(A)) ), As),
     ends(open(P, write, _, [alias(foo)]), E), close(foo), ends(write(bar, c), F),
     bytes_of(o, Bs)), As/E/F/Bs,
    [[foo, bar]/permission_error(open, source_sink, alias(foo))/existence_error(stream, bar)/[97, 98]]).
law((source(text, S), source(empty, T), set_stream(S, alias(one)), set_stream(T, alias(one)), findall(X,
     ( stream_property(U, alias(one)), ( U == T -> X = second ; X = first ) ), Us), close(S),
     close(T)), Us, [[second]]).
law((source(text, S), member(A, [1, "a", f(x), _, [], '']), ends(set_stream(S, alias(A)), E)), A-E,
    [1-type_error(atom, 1), "a"-type_error(atom, "a"), f(x)-type_error(atom, f(x)),
     _-instantiation_error, []-yes, ''-yes]).
law((source(text, S), set_stream(S, alias(gone)), close(gone), ends(get_char(gone, _), E),
     ends(is_stream(gone), F)), E/F, [existence_error(stream, gone)/no]).
law((source(text, S), set_input(S), get_char(C), close(S), current_input(I),
     stream_property(I, alias(A))), C/A, [h/user_input]).
law((open_null_stream(S), set_output(S), close(S), current_output(O), stream_property(O, alias(A))), A,
    [user_output]).
law((member(G, [current_input(foo), current_output(user_output), current_input(12),
     current_output(f(x)), is_stream(foo), is_stream(user_input), is_stream(_), is_stream(12)]),
     ends(G, E)), G-E,
    [current_input(foo)-domain_error(stream, foo),
     current_output(user_output)-domain_error(stream, user_output),
     current_input(12)-domain_error(stream, 12), current_output(f(x))-domain_error(stream, f(x)),
     is_stream(foo)-no, is_stream(user_input)-yes, is_stream(_)-no, is_stream(12)-no]).
law((open_null_stream(S), current_output(S)), x, []).
law((source(text, S), close(S), current_input(S)), x, []).

% A handle is an atomic value that is no atom, and shows what it is.
law((source(text, S), findall(T, ( member(T, [var, atom, atomic, blob, compound, callable, is_stream]),
     G =.. [T, S], catch(G, _, fail) ), Ts), blob(S, B), close(S), format(atom(A), "~q", [S]),
     ( sub_atom(A, 0, _, _, '<stream>(0x') -> W = handle ; W = A )), Ts/B/W,
    [[atomic, is_stream]/stream/handle]).
law((source(text, S), member(G, [atom_length(S, _), atom_codes(S, _), S @< a, S @< 1, S @< "s",
     S @< f(x), S == S]), ends(G, E), functor(G, N, _)), N/E,
    [atom_length/type_error(string, s), atom_codes/type_error(atom, s), (@<)/yes, (@<)/no, (@<)/no,
     (@<)/yes, (==)/yes]).

% One value for a stream that is read and one that is written.
pair(P, R, W) :- open_string("abc. def.", R), at(o, F), open(F, write, W), stream_pair(P, R, W).
law((pair(P, R, W), stream_pair(P, A, B), A == R, B == W, get_char(P, C), write(P, x), read(P, T),
     nl(P), flush_output(P), bytes_of(o, Bs), close(P),
     findall(S, ( member(S-X, [p-P, r-R, w-W]), is_stream(X) ), Left)), C/T/Bs/Left,
    [a/bc/[120, 10]/[]]).
% What is set for a pair holds for both, if there is no name or place in it.
law((pair(P, R, W), member(A, [encoding(iso_latin_1), buffer(line), eof_action(reset), timeout(3),
     file_name(bar), record_position(false), alias(both), line_position(7), foo(1)]),
     ends(set_stream(P, A), E), functor(A, N, 1), findall(V, ( member(S, [R, W]), functor(Q, N, 1),
     ends(stream_property(S, Q), yes), stream_property(S, Q), arg(1, Q, V) ), Vs)), N-E-Vs,
    [encoding-yes-[iso_latin_1, iso_latin_1], buffer-yes-[line, line], eof_action-yes-[reset, eof_code],
     timeout-yes-[3.0, 3.0], file_name-yes-[bar, bar], record_position-yes-[],
     alias-type_error(stream, s)-[], line_position-type_error(stream, s)-[],
     foo-domain_error(stream_attribute, foo(1))-[]]).
law((pair(P, _, _), member(G, [stream_property(P, mode(_)), stream_property(P, input),
     stream_property(P, output), stream_property(P, end_of_stream(_)), stream_property(P, alias(_)),
     at_end_of_stream(P), set_stream_position(P, '$stream_position'(0, 1, 0, 0)),
     set_stream(P, type(binary))]), ends(G, E)), E,
    [yes, yes, no, yes, no, no, yes, permission_error(encoding, stream, s)]).
law((pair(P, R, W), close(R), ends(get_char(P, _), E), ends(write(P, x), F), stream_pair(P, A, B),
     ( var(A) -> X = none ; X = A ), ( B == W -> Y = same ; Y = B ), close(P),
     ends(is_stream(P), G)), E/F/X/Y/G, [existence_error(stream, s)/yes/none/same/no]).
law((pair(P, _, W), close(W), ends(get_char(P, C), E), ends(write(P, x), F), close(P),
     ends(close(P), G), ends(get_char(P, _), H)), C/E/F/G/H,
    [a/yes/existence_error(stream, s)/yes/existence_error(stream, s)]).
law((pair(P, R, W), set_input(P), current_input(I), ( I == R -> X = the_part ; X = other ),
     set_output(P), current_output(O), ( O == W -> Y = the_part ; Y = other ), set_output(user_output),
     set_input(user_input), close(P)), X/Y, [the_part/the_part]).
law((pair(P, R, W), member(G, [stream_pair(_, W, R), stream_pair(_, R, R), stream_pair(_, R, _),
     stream_pair(_, foo, W), stream_pair(_, R, foo), stream_pair(P, R, W), stream_pair(P, W, R),
     stream_pair(user_input, _, _), stream_pair(foo, _, _), stream_pair(_, _, _),
     stream_pair(1, _, _)]), ends(G, E)), E,
    [permission_error(read, stream, s), permission_error(write, stream, s), instantiation_error,
     existence_error(stream, foo), existence_error(stream, foo), yes, uninstantiation_error(s), yes,
     existence_error(stream, foo), instantiation_error, type_error(stream_pair, 1)]).

% Streams with something to read. Nothing is waited for if one is ready.
law((source(text, F), member(L-T, [[F]-0, [F, F]-0, [F]-infinite, [F]- -1, [F]-1r3, []-0]),
     wait_for_input(L, R, T), length(R, N)), T/N, [0/1, 0/2, infinite/1, -1/1, 1r3/1, 0/0]).
law((source(string, S), ends(wait_for_input([S], _, 0), E), open_null_stream(N),
     ends(wait_for_input([N], _, 0), F)), E/F,
    [domain_error(waitable_stream, s)/permission_error(read, stream, s)]).
law((source(text, F), member(G, [wait_for_input([F], _, foo), wait_for_input([F], _, _),
     wait_for_input([F], _, "1"), wait_for_input([_], _, 0), wait_for_input([foo], _, 0),
     wait_for_input([f(x)], _, 0), wait_for_input(_, _, 0), wait_for_input(foo, _, 0),
     wait_for_input([F|_], _, 0), wait_for_input([F|a], _, 0), wait_for_input([F], foo, 0),
     wait_for_input([F], [], 0), wait_for_input([user_output], _, 0)]), ends(G, E)), E,
    [yes, yes, yes, instantiation_error, existence_error(stream, foo), domain_error(stream, f(x)),
     instantiation_error, type_error(list, foo), instantiation_error, type_error(list, [s|a]), no, no,
     permission_error(read, stream, user_output)]).
law((source(text, F), get_char(F, _), wait_for_input([F], A, 0), read_string(F, _, _),
     wait_for_input([F], B, 0), close(F), length(A, N), length(B, M),
     ends(wait_for_input([F], _, 0), E)), N/M/E, [1/1/existence_error(stream, s)]).

% Prompts are text, or what can be shown as text.
law((member(V, [a, "b", 1, 1.5, [c], [], '', f(x), _]), prompt(Old, Old), ends(prompt(_, V), E),
     prompt(New, Old)), V-E-New,
    [a-yes-a, "b"-type_error(atom, "b")-'|: ', 1-type_error(atom, 1)-'|: ',
     1.5-type_error(atom, 1.5)-'|: ', [c]-type_error(atom, [c])-'|: ', []-yes-[], ''-yes-'',
     f(x)-type_error(atom, f(x))-'|: ', _-instantiation_error-'|: ']).
law((member(V, [a, "b", 1, 1.5, [c], [], '', f(x), _]), ends(prompt1(V), E)), V-E,
    [a-yes, "b"-yes, 1-yes, 1.5-yes, [c]-yes, []-yes, ''-yes, f(x)-type_error(string, f(x)), ''-yes]).

% The streams of the program itself can be others for a while.
law((open_string("a. b.", I), at(o, P), open(P, write, O), at(e, Q), open(Q, write, E),
     stream_property(I0, alias(user_input)), stream_property(O0, alias(user_output)),
     stream_property(E0, alias(user_error)), setup_call_cleanup(set_prolog_IO(I, O, E), ( read(X),
     write(X), write(user_error, X), write(user_output, X) ), set_prolog_IO(I0, O0, E0)), findall(M,
     ( member(S, [I, O, E]), is_stream(S), stream_property(S, mode(M)) ), Ms), close(O), close(E),
     bytes_of(o, Bs), bytes_of(e, Cs)), X/Ms/Bs/Cs, [a/[read, write, write]/[97, 97]/[97]]).
law((open_null_stream(O), open_string("", I), member(G, [set_prolog_IO(O, O, O), set_prolog_IO(I, I, I),
     set_prolog_IO(_, O, O), set_prolog_IO(I, _, O), set_prolog_IO(I, O, _), set_prolog_IO(foo, O, O),
     set_prolog_IO(I, O, I)]), ends(G, E)), E,
    [permission_error(read, stream, s), permission_error(write, stream, s), instantiation_error,
     instantiation_error, instantiation_error, existence_error(stream, foo),
     permission_error(write, stream, s)]).
% What the system cannot do with a file.
law((open('/dev/full', write, S), ends(write(S, abc), A), ends(flush_output(S), B),
     close(S, [force(true)])), A/B, [yes/io_error(write, s)]).
law((open('.', read, S), ends(get_char(S, _), A), ends(read(S, _), B), ends(close(S), C)), A/B/C,
    [io_error(read, s)/io_error(read, s)/yes]).
law((put_bytes(there, []), at(there, F), atom_concat(F, '/a', P), ends(open(P, read, _), E0),
     E0 =.. [E|_], ends(open('/', write, _), D0), D0 =.. [D|_]), E/D,
    [existence_error/existence_error]).

% Who may do what with a file that a program creates, and names that lead nowhere.
law((member(C, [[], [read], [write], [execute], [default], [all], [read, write], [read, execute],
     [write, execute]]), gensym(created, F), at(F, P), open(P, write, S, [create(C)]), write(S, x),
     close(S), findall(M, ( member(M, [read, write, execute]), access_file(P, M) ), Ms)), C-Ms,
    [[]-[], [read]-[read], [write]-[read, write], [execute]-[execute], [default]-[read, write],
     [all]-[read, write, execute], [read, write]-[read, write], [read, execute]-[read, execute],
     [write, execute]-[read, write, execute]]).
law((member(C, [_, foo, [foo], [read|_], read, [default, read]]), at(not_created, P),
     ends(( open(P, write, S, [create(C)]), close(S) ), E),
     ( exists_file(P) -> delete_file(P), X = there ; X = absent )), C-E-X,
    [_-instantiation_error-absent, foo-type_error(list, foo)-absent, [foo]-yes-there,
     [read|_]-instantiation_error-absent, read-type_error(list, read)-absent,
     [default, read]-yes-there]).
law((at(there_already, P), open(P, write, S, []), close(S), open(P, write, T, [create([read])]),
     close(T), findall(M, ( member(M, [read, write, execute]), access_file(P, M) ), Ms)), Ms,
    [[read, write]]).
law((at(loop1, P), at(loop2, Q), link_file(Q, P, symbolic), link_file(P, Q, symbolic),
     member(M, [read, write, append, update]), ends(open(P, M, _), E0), functor(E0, E, _)), M-E,
    [read-representation_error, write-representation_error, append-representation_error,
     update-representation_error]).
law((numlist(1, 5000, L), findall(0'a, member(_, L), Cs), atom_codes(A, Cs), member(M, [read, write]),
     ends(open(A, M, _), E0), E0 =.. [E, K|_]), M-E-K,
    [read-representation_error-max_path_length, write-representation_error-max_path_length]).
law((at(gone, P), ends(open(P, read, _), E0), E0 =.. [E, K|_],
     ends(open(P, write, _, [create([nosuch])]), F0), F0 =.. [F|_]), E-K-F,
    [existence_error-source_sink-yes]).

:- initialization(( check_laws(streams), place(D), delete_directory_and_contents(D), halt )).
