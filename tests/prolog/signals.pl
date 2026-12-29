% Signals: when what the program does about one runs, what holds it back, and
% operations that wait while one comes.
:- use_module(laws).
:- use_module(library(process)).
:- use_module(library(unix), [kill/2]).
:- discontiguous law/3.

send(Signal) :- current_prolog_flag(pid, Me), process_kill(Me, Signal).
note(X) :- nb_getval(notes, L), append(L, [X], More), nb_setval(notes, More).
thrown(Signal) :- note(Signal), throw(ball(Signal)).
refuses(_) :- fail.
twice(Signal) :- note(Signal).
twice(Signal) :- note(Signal).
again(Signal) :-
    nb_getval(depth, N), M is N + 1, nb_setval(depth, M),
    (   N < 3 -> note(in(N)), send(Signal), note(out(N)) ; true ).

with(Signal, Handler, Goal) :-
    setup_call_cleanup(on_signal(Signal, Old, Handler), Goal, on_signal(Signal, _, Old)).
all(Handler, Goal) :- with(usr1, Handler, with(usr2, Handler, with(hup, Handler, Goal))).
% What was noted while the goal ran, and for all three signals.
noted(Goal, Notes) :- noted(note, Goal, Notes).
noted(Handler, Goal, Notes) :-
    nb_setval(notes, []),
    all(Handler, ( catch(Goal, Ball, note(Ball)) -> true ; note(failed) )),
    nb_getval(notes, Notes).

% An interrupt addressed to this execution obeys the current reaction.
% A protected sequence retains its delivery until its last operation.
interrupts(Handler,Goal,L) :-
    nb_setval(notes,[]), with(int,Handler,Goal), nb_getval(notes,L).
law(interrupts(note,(prolog_interrupt,note(next)),L),L,[[int,next]]).
law(interrupts(note,(sig_atomic((prolog_interrupt,note(inside))),note(outside)),L),
    L,[[inside,int,outside]]).
law(interrupts(ignore,(prolog_interrupt,note(next)),L),L,[[next]]).
law(interrupts(throw,catch((prolog_interrupt,note(late)),error(E,_),note(E)),L),
    L,[[signal(int,2)]]).
% A normal call in a worker targets that worker. The end of its
% protected region precedes delivery. The parent never gets the signal.
received(S) :- thread_self(Me), thread_send_message(main, received(Me,S)).
worker_interrupt :-
    sig_atomic((prolog_interrupt, thread_send_message(main, protected))),
    thread_send_message(main, resumed).
law(with(int, received,
        ( thread_create(worker_interrupt,T,[]), thread_join(T,true),
          thread_get_message(main,A,[timeout(3)]), thread_get_message(main,B,[timeout(3)]),
          thread_get_message(main,C,[timeout(3)]), B == received(T,int) )),
    A-C,[protected-resumed]).

% A signal that comes while the goal waits.
meanwhile(Goal) :-
    current_prolog_flag(pid, Me),
    format(atom(Command), 'sleep 0.2; kill -USR1 ~w', [Me]),
    setup_call_cleanup(process_create(path(sh), ['-c', Command], [process(Id)]), Goal, process_wait(Id, _)).

% The goal reads a text of which only the first part has come. The handler sends the
% rest, so a handler that had to wait for the reading would wait for ever. The sender
% of the first part stays until the handler has opened its end.
half(First, Rest, S, Goal) :-
    tmp_file(half, File),
    process_create(path(mkfifo), [File], []),
    current_prolog_flag(pid, Me),
    Command = 'exec 3<>"$0"; printf "$1" >&3; sleep 0.2; kill -USR1 "$2"; while test -p "$0"; do sleep 0.02; done',
    process_create(path(sh), ['-c', Command, File, First, Me], [process(Id)]),
    nb_setval(rest, File-Rest),
    setup_call_cleanup(open(File, read, S, [encoding(utf8), bom(false)]), Goal,
                       ( close(S), catch(delete_file(File), _, true), process_wait(Id, _) )).
rest(_) :-
    nb_getval(rest, File-Rest),
    open(File, append, S, [encoding(octet)]), delete_file(File), write(S, Rest), close(S).
in_halves(Rest, S, Goal) :- with(usr1, rest, half('ab', Rest, S, Goal)).

law(noted((note(a), send(usr1), note(b)), L), L, [[a, usr1, b]]).
law(noted(( send(usr1), send(usr2), send(hup), note(a) ), L), L, [[usr1, usr2, hup, a]]).
law(noted(( sig_atomic(( send(usr1), send(hup), send(usr2), note(a) )), note(b) ), L), L, [[a, usr2, usr1, hup, b]]).
law(noted(( sig_atomic(( send(usr1), send(usr1), note(a) )), note(b) ), L), L, [[a, usr1, b]]).
law(noted(refuses, ( note(a), send(usr1), note(b) ), L), L, [[a, b]]).
law(noted(twice, ( send(usr1), note(a), fail ), L), L, [[usr1, a, failed]]).
law(noted(thrown, ( note(a), send(usr1), note(b) ), L), L, [[a, usr1, ball(usr1)]]).
law(noted(thrown, ( catch(( send(usr1), note(a) ), ball(S), note(got(S))), note(b) ), L), L, [[usr1, got(usr1), b]]).
law(noted(ignore, ( send(usr1), note(a) ), L), L, [[a]]).
law(noted(again, ( nb_setval(depth, 0), send(usr1), note(a) ), L), L, [[in(0), in(1), in(2), out(2), out(1), out(0), a]]).
law(( noted(with(usr1, throw, catch(( send(usr1), note(a) ), error(signal(S, N), _), true)), L), current_signal(S, M, _), N == M ),
    S-L, [usr1-[]]).
law(noted(with(usr1, nosuch, catch(( send(usr1), note(a) ), error(E, _), note(E))), L), L,
    [[existence_error(procedure, nosuch/1)]]).

% What is done to its end first.
law(noted(( sig_atomic(( findall(X, ( member(X, [1, 2]), send(usr1), note(X) ), _), note(end) )), note(z) ), L), L,
    [[1, 2, end, usr1, z]]).
law(noted(( findall(X, ( member(X, [1, 2]), send(usr1), note(X) ), _), note(end) ), L), L, [[usr1, 1, usr1, 2, end]]).
law(noted(( sig_atomic(( \+ ( send(usr1), note(in), fail ), note(end) )), note(z) ), L), L, [[in, end, usr1, z]]).
law(noted(( sig_atomic(( ( send(usr1), note(if) -> note(then) ; true ), note(end) )), note(z) ), L), L, [[if, then, end, usr1, z]]).
law(noted(( sig_atomic(( forall(member(X, [1, 2]), ( send(usr1), note(X) )), note(end) )), note(z) ), L), L, [[1, 2, end, usr1, z]]).
law(noted(( sig_atomic(( sig_atomic(( send(usr1), note(in) )), note(out) )), note(z) ), L), L, [[in, out, usr1, z]]).
law(noted(( sig_atomic(( send(usr1), note(a), fail )) ; note(b) ), L), L, [[a, usr1, b]]).
law(noted(( catch(sig_atomic(( send(usr1), note(a), throw(x) )), x, note(got)), note(b) ), L), L, [[a, usr1, got, b]]).
law(noted(setup_call_cleanup(( send(usr1), note(setup) ), note(goal), note(cleanup)), L), L, [[setup, usr1, goal, cleanup]]).
law(noted(( setup_call_cleanup(true, note(goal), ( send(usr1), note(c1), note(c2) )), note(after) ), L), L,
    [[goal, c1, c2, usr1, after]]).
law(( sig_atomic(member(X, [1, 2])) ; X = 3 ), X, [1, 3]).
law(sig_atomic(fail), x, []).
law(sig_atomic(throw(x)), x, throws(x)).
law(sig_atomic(_), x, raises(instantiation_error)).

% Loops, and operations that wait.
law(noted(thrown, meanwhile(( repeat, fail )), L), L, [[usr1, ball(usr1)]]).
law(noted(thrown, meanwhile(( between(1, inf, _), fail )), L), L, [[usr1, ball(usr1)]]).
law(noted(thrown, meanwhile(forall(repeat, true)), L), L, [[usr1, ball(usr1)]]).
law(noted(thrown, meanwhile(sleep(60)), L), L, [[usr1, ball(usr1)]]).
law(( get_time(T0), noted(meanwhile(sleep(0.6)), L), get_time(T), ( T - T0 >= 0.59 -> D = long ; D = short ) ), L-D, [[usr1]-long]).
law(( process_create(path(sleep), ['60'], [process(Id)]), noted(thrown, meanwhile(process_wait(Id, _)), L),
      process_kill(Id), process_wait(Id, _) ), L, [[usr1, ball(usr1)]]).
law(( process_create(path(sleep), ['0.5'], [process(Id)]), noted(meanwhile(process_wait(Id, E)), L) ), L-E, [[usr1]-exit(0)]).
law(in_halves('c. def. ', S, ( read(S, X), read(S, Y) )), X-Y, [abc-def]).
law(in_halves('c. def. ', S, ( get_char(S, A), get_char(S, B), get_char(S, C), character_count(S, N) )), [A, B, C, N], [[a, b, c, 3]]).
law(in_halves('c. def. ', S, with_output_to(string(X), ( current_output(O), copy_stream_data(S, O, 5) ))), X, ["abc. "]).
law(in_halves('c. def. ', S, read_string(S, 5, X)), X, ["abc. "]).
law(with(usr1, rest, half('', 'c. ', S, ( wait_for_input([S], R, infinite), R == [S], read(S, X) ))), X, [c]).
law(( atom_codes(Rest, [0xa9, 0'., 0' ]), with(usr1, rest, half('a\\303', Rest, S, read(S, X))), atom_codes(X, Codes) ), Codes, [[0'a, 0xe9]]).

law(( on_signal(usr1, A, note), on_signal(usr1, B, other:note), on_signal(usr1, C, throw), on_signal(usr1, D, default),
      on_signal(usr1, E, E) ), [A, B, C, D, E], [[default, note, other:note, throw, default]]).
law(( on_signal('SIGUSR1', _, note), on_signal(usr1, A, ignore), on_signal(usr1, B, default) ), A-B, [note-ignore]).
law(on_signal(_, _, note), x, raises(instantiation_error)).
law(on_signal(foo, _, note), x, raises(domain_error(signal, foo))).
law(on_signal(3.5, _, note), x, raises(type_error(signal_name, 3.5))).
law(on_signal(0, _, note), x, raises(type_error(signal, 0))).
law(on_signal(usr1, _, f(x)), x, raises(type_error(signal_handler, f(x)))).
law(on_signal(usr1, _, _:note), x, raises(instantiation_error)).
law(current_signal(X, 9, _), X, [kill]).
law(current_signal(nosuch, _, _), x, []).
law(( with(usr2, note, current_signal(usr2, _, X)) ), X, [note]).
law(( prolog_alert_signal(Old, hup), prolog_alert_signal(X, Old) ), X, [hup]).
law(prolog_alert_signal(_, foo), x, raises(domain_error(signal, foo))).
law(kill(_,0), x, raises(instantiation_error)).
law(kill(bad,0), x, raises(type_error(pid,bad))).
law((current_prolog_flag(pid,P),kill(P,_)), x, raises(instantiation_error)).
law((current_prolog_flag(pid,P),kill(P,0)), x, raises(domain_error(signal,0))).
law((current_prolog_flag(pid,P),kill(P,unknown_signal)), x,
    raises(domain_error(signal,unknown_signal))).

:- initialization(( check_laws(signals), halt ), main).
