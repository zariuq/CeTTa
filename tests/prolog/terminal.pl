% One key at a time, and a copy of what is said at the terminal.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(readutil)).
:- discontiguous law/3.

:- set_prolog_flag(debug_on_error, false).
:- set_prolog_flag(backtrace, false).

% Text is what the user types while Goal runs.
typing(Text, Goal) :-
    setup_call_cleanup(( open_string(Text, S), stream_property(Old, alias(user_input)),
                         set_stream(S, alias(user_input)) ),
                       once(Goal),
                       ( set_stream(Old, alias(user_input)), close(S) )).
keys(Text, Codes) :- typing(Text, keys(Codes)).
keys([Code|Codes]) :- get_single_char(Code), ( Code == -1 -> Codes = [] ; keys(Codes) ).

% What a protocol has of the output of Goal, which nobody sees.
copied(Goal, Text) :- copied(Goal, protocol, Text).
copied(Goal, Start, Text) :-
    tmp_file(protocol, File), tmp_file(output, Other),
    setup_call_cleanup(( open(Other, write, Out), stream_property(Out0, alias(user_output)),
                         stream_property(Error0, alias(user_error)),
                         set_stream(Out, alias(user_output)), set_stream(Out, alias(user_error)) ),
                       ( call(Start, File), call_cleanup(once(Goal), noprotocol) ),
                       ( set_stream(Out0, alias(user_output)), set_stream(Error0, alias(user_error)),
                         close(Out), delete_file(Other) )),
    read_file_to_string(File, Text, []),
    delete_file(File).

% A line of other input is one key.
law(keys("a\nb\n", K), K, [[97, 98, -1]]).
law(keys("abc\nd\n", K), K, [[97, 100, -1]]).
law(keys("\n\na\n", K), K, [[10, 10, 97, -1]]).
law(keys("  a\n\tb\n", K), K, [[97, 98, -1]]).
law(keys("", K), K, [[-1]]).
law(keys("a", K), K, [[97, -1]]).
law(keys("ž\n", K), K, [[382, -1]]).
law(typing("a\n", get_single_char(0'b)), x, []).
law(typing("a\n", get_single_char(a)), x, []).
law(typing("ab\nfoo.\n", ( get_single_char(C), read(user_input, X) )), C-X, [97-foo]).

law(tty_get_capability(1,number,_),ok,raises(type_error(atom,1))).
law(tty_get_capability(_,string,_),ok,raises(instantiation_error)).

% The protocol has what is written for the user and what the user types.
law(copied(( write(user_output, a), nl(user_output) ), T), T, ["a\n"]).
law(copied(( write(user_output, a), write(user_error, b), write(user_output, c) ), T), T, ["abc"]).
law(copied(true, T), T, [""]).
law(copied(( write(user_output, a), noprotocol, write(user_output, b) ), T), T, ["a"]).
law(copied(typing("foo.\n", ( read(user_input, X), write(user_output, X) )), T), T, ["foo"]).
law(copied(( tmp_file(other, F), open(F, write, S), write(S, a), close(S), delete_file(F) ), T), T,
    [""]).

% It has the streams that had the names of the user when it began, whatever has them later.
other_output(S, Goal) :-
    stream_property(U, alias(user_output)), tmp_file(other, F),
    setup_call_cleanup(( open(F, write, S), set_stream(S, alias(user_output)) ), Goal,
                       ( set_stream(U, alias(user_output)), close(S), delete_file(F) )).
law(copied(( write(user_output, a), stream_property(U, alias(user_output)),
    other_output(S, ( write(user_output, b), write(U, c), write(S, d) )), write(user_output, e) ),
    T), T, ["ace"]).
law(other_output(S, copied(( write(user_output, a), write(S, b), write(user_error, c) ), T)), T,
    ["ac"]).
law(typing("a b", copied(( get_char(user_input, A), get_char(user_input, B), get_char(user_input, C),
                           write(user_output, C/B/A) ), T)), T, ["a bb/ /a"]).
% What is caught in a text is not said to the user.
law(copied(( with_output_to(string(_), ( write(a), print(b) )), format(user_output, "~s", [`xyz`]) ),
    T), T, ["xyz"]).
law(copied(( format(user_output, "~w~t~8|~w~n", [a, b]),
    print_message_lines(user_error, 'X ', ['abc'-[], nl]) ), T), T, ["a       b\nX abc\n"]).
law(copied(( write(user_output, 'é\u20AC\n'), put_char(user_output, '\U0001F600') ), T), T, ["é€\n😀"]).

% One protocol at a time.
law(protocolling(F), F, []).
law(noprotocol, x, [x]).
kept(Goal, Value) :-
    tmp_file(protocol, F), nb_setval(protocol_file, F),
    call_cleanup(( protocol(F), once(Goal) ), noprotocol),
    ( nonvar(Value) -> true ; read_file_to_string(F, Value, []) ).
law(kept(( nb_getval(protocol_file, F), protocolling(G), ( F == G -> X = same ; X = other ) ), x), X,
    [same]).
law(kept(( nb_getval(protocol_file, F), atom_string(F, S), protocol(S), protocolling(G),
    ( F == G -> X = same ; X = other ) ), x), X, [same]).
law(kept(( tmp_file(second, F), protocol(F), protocolling(G), ( F == G -> X = second ; X = first ) ),
    x), X, [second]).

% A file can be written again or added to.
twice(Start, Text) :-
    tmp_file(protocol, F), tmp_file(output, O),
    open(O, write, Out), stream_property(Out0, alias(user_output)), set_stream(Out, alias(user_output)),
    call_cleanup(( protocol(F), write(user_output, one), noprotocol,
                   call(Start, F), write(user_output, two), noprotocol ),
                 ( set_stream(Out0, alias(user_output)), close(Out) )),
    read_file_to_string(F, Text, []).
law(twice(protocol, T), T, ["two"]).
law(twice(protocola, T), T, ["onetwo"]).

% Errors.
law(protocol(_), x, raises(instantiation_error)).
law(protocola(_), x, raises(instantiation_error)).
law(protocol(f(x)), x, raises(type_error(string, f(x)))).
law(protocol('/nosuchdirectory/file'), x,
    raises(existence_error(source_sink, '/nosuchdirectory/file'))).
law(protocola("/nosuchdirectory/file"), x,
    raises(existence_error(source_sink, "/nosuchdirectory/file"))).

:- initialization(( check_laws(terminal), halt )).
