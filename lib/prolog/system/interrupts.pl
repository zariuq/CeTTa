/* What a signal does whose reaction is debug, as that of Ctrl-C while the prompt runs a
 * query: the program waits until a key says how it goes on. */
:- module(system_interrupts, ['$interrupted'/1]).
:- multifile prolog:message//1.

prolog:message(interrupt(begin)) --> [ 'Action (h for help) ? ', flush ].
prolog:message(interrupt(end)) --> [ 'continue' ].

/* The signal can come again before the key does. Then that question is over, and
 * the same is asked once more. */
'$interrupted'(_) :-
    (   nb_current('$asks_for_key', true) -> throw('$asked_again') ; ask   ).

ask :-
    print_message(debug, interrupt(begin)),
    catch(setup_call_cleanup(nb_setval('$asks_for_key', true), key(Key),
                             nb_setval('$asks_for_key', false)),
          '$asked_again', true),
    (   var(Key) -> ask
    ;   last(Key, Goal) -> call(Goal)
    ;   answer(Key), ask
    ).

/* What has been typed before is for the program, which may not have read it yet. So the
 * key is not taken from the stream that the program reads. */
key(Key) :-
    (   stream_property(user_input, tty(true)),
        catch(open('/dev/tty', read, Terminal), error(_, _), fail)
    ->  call_cleanup(with_tty_raw(get_code(Terminal, Key)), close(Terminal))
    ;   get_single_char(Key)
    ).

last(0'a, abort) :- tell("abort", []).
last(0'c, print_message(debug, interrupt(end))).
last(0'e, end) :- tell("exit (status 4)", []).
last(-1, end) :- tell("EOF: exit (status 4)", []).
last(4, Goal) :- last(-1, Goal).

/* The program goes on if a goal of at_halt/1 cancels its end. */
end :- ( '$run_at_halt'(4) -> '$end'(4) ; true ).

answer(0'b) :- !, tell("break", []), break.
answer(0'p) :- !, current_prolog_flag(pid, Process), tell("PID: ~w", [Process]).
answer(Key) :- memberchk(Key, `h?`), !,
    tell("Options:~n\c
          a:           abort         b:           break~n\c
          c:           continue      e:           exit~n\c
          p:           show PID      h (?):       help", []).
answer(_) :- tell("Unknown option (h for help)", []).

tell(Format, Arguments) :- format(user_error, Format, Arguments), nl(user_error).
