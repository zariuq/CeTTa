:- module(process, [
    process_create/3, process_which/2, process_wait/2, process_wait/3, process_release/1,
    process_id/1, process_id/2, is_process/1, process_kill/1, process_kill/2,
    process_group_kill/1, process_group_kill/2, process_set_method/1
]).
:- autoload(library(error)).
:- autoload(library(option)).

/* Other programs. One that is started goes on when the session ends. */

/* The program is looked up from the caller's directory, not from the one that
 * it is to run in. */
process_create(Program, Arguments, Options0) :-
    '$options'(Options0, Options),
    (   select_option(cwd(Place), Options, Others)
    ->  absolute_file_name(Place, Directory, []),
        ( exists_directory(Directory) -> true ; existence_error(directory, Place) ),
        Settings = [cwd(Directory)|Others]
    ;   Settings = Options ),
    ( process_which(Program, File) -> true ; existence_error(source_sink, Program) ),
    '$process_create'(File, Arguments, Settings).

process_which(Program, File) :-
    absolute_file_name(Program, File, [access(execute), file_errors(fail)]).

process_wait(Process, Status) :- process_wait(Process, Status, []).
process_wait(Process, Status, Options) :- '$process_wait'(Process, Status, Options).
process_release(Process) :- process_wait(Process, _).

process_kill(Process) :- process_kill(Process, term).
process_kill(Process, Signal) :- '$process_kill'(Process, Signal).
process_group_kill(Group) :- process_group_kill(Group, term).
process_group_kill(Group, Signal) :- '$process_group_kill'(Group, Signal).

process_id(Pid) :- '$process_id'(Pid).
process_id(Pid, Pid).
is_process(Pid) :- '$is_process'(Pid).

/* There is one way here to start a program. */
process_set_method(Method) :-
    must_be(atom, Method),
    ( memberchk(Method, [fork, vfork, spawn]) -> true
    ; domain_error(process_create_method, Method) ).
