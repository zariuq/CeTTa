% The question that a signal asks whose reaction is debug, as that of Ctrl-C at the
% prompt: what the keys do, and what becomes of the goal that was interrupted.
:- use_module(laws).
:- use_module(library(process)).
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3, said/1, on/0.
:- set_prolog_flag(debug_on_error, false).

user:message_hook(Term, Kind, _) :-
    on, Kind \== silent, Kind \== banner,
    ( ( Term = query(_) ; Term = if_tty(_) ) -> true ; assertz(said(Kind-Term)) ).

% The signal comes while this waits.
send :-
    current_prolog_flag(pid, Me),
    process_create(path(sh), ['-c', 'sleep 0.1; kill -USR1 "$0"', Me], [process(Id)]),
    sleep(0.4), process_wait(Id, _).
note(X) :- assertz(said(X)).

% What is said and noted while the text is typed and the signal comes in a goal.
typed(Text, Goal, Said) :-
    setup_call_cleanup(
        ( open_string(Text, S), stream_property(Old, alias(user_input)), set_stream(S, alias(user_input)),
          on_signal(usr1, Before, debug), assertz(on) ),
        ( catch(Goal, Ball, note(ball(Ball))) -> true ; note(failed) ),
        ( retractall(on), on_signal(usr1, _, Before), set_stream(Old, alias(user_input)), close(S) )),
    findall(X, retract(said(X)), Said).

% It is a message, and so is that the goal goes on.
law(typed("c\n", ( note(one), send, note(two) ), S), S, [[one, debug-interrupt(begin), debug-interrupt(end), two]]).
law(typed("c\nc\n", ( send, note(one), send, note(two) ), S), S,
    [[debug-interrupt(begin), debug-interrupt(end), one, debug-interrupt(begin), debug-interrupt(end), two]]).
% The answers of the goal and its failure are as without the signal.
law(typed("c\n", ( findall(X, ( member(X, [1, 2, 3]), ( X == 2 -> send ; true ) ), L), note(L) ), S), S,
    [[debug-interrupt(begin), debug-interrupt(end), [1, 2, 3]]]).
law(typed("c\n", ( send, fail ), S), S, [[debug-interrupt(begin), debug-interrupt(end), failed]]).

% At the prompt: the query is given up, and the next one is read.
law(typed("send, note(two).\na\nnote(three).\n", prolog, S), S, [[debug-interrupt(begin), informational-unwind(abort), three]]).
law(typed("send, note(two).\nc\nnote(three).\n", prolog, S), S, [[debug-interrupt(begin), debug-interrupt(end), two, three]]).
% A key that says nothing is asked for again, and the list of the keys leads back to the question.
law(typed("send, note(two).\nz\nh\nc\n", prolog, S), S,
    [[debug-interrupt(begin), debug-interrupt(begin), debug-interrupt(begin), debug-interrupt(end), two]]).

% Every prompt gives Ctrl-C this meaning.
law(( on_signal(int, Old, default), typed("on_signal(int, X, X), note(X).\n", prolog, S), on_signal(int, _, Old) ), S, [[debug]]).
law(( on_signal(int, Old, ignore), typed("on_signal(int, X, X), note(X).\n", break, S), on_signal(int, _, Old) ), S, [[debug]]).

% SWI-Prolog holds such a signal back as long as it loads a file.
:- initialization(( check_laws(interrupts), halt ), main).
