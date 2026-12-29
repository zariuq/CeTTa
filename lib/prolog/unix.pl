:- module(unix, [pipe/2, kill/2]).
:- autoload(library(error), [type_error/2, instantiation_error/1]).

% The reader and writer have independent stream positions and lifetimes.
pipe(Read, Write) :- '$pipe'(Read, Write).

% Share the process interface's signal names and delivery rules.
kill(Pid, Signal) :-
    ( var(Pid) -> instantiation_error(Pid)
    ; integer(Pid) -> '$process_kill'(Pid, Signal)
    ; type_error(pid, Pid)
    ).
