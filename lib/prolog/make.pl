/* Loads again what has changed since it was loaded. */
:- module(make, [make/0, make_reload_file/1]).
:- autoload(library(check), [list_undefined/0, list_void_declarations/0]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(lists), [list_to_set/2]).
:- multifile prolog:make_hook/2, prolog:message//1.
:- dynamic prolog:make_hook/2.

/* make/0: prolog:make_hook(before, Files) is called first, prolog:make_hook(after, Files) at the end.
 * If the second one fails, the program is searched for undefined predicates. */
make :-
    findall(File, changed(File), Files0), list_to_set(Files0, Files),
    ignore(hook(before, Files)), print_message(silent, make(reload(Files))),
    forall(member(File, Files), make_reload_file(File)),
    print_message(silent, make(done(Files))),
    ( hook(after, Files) -> true ; list_undefined, list_void_declarations ).
hook(When, Files) :- prolog:make_hook(When, Files), !.

/* changed(-File): a file of the program that is newer than it was when it was loaded, or that includes
 * such a one. */
changed(File) :-
    source_file(File),
    ( source_file_property(File, modified(Loaded)), Source = File
    ; source_file_property(File, includes(Source, Loaded)) ),
    catch(time_file(Source, Time), error(_, _), fail), Time > Loaded+0.001.

/* make_reload_file(+File): into the module that has loaded it, with the options given there. */
make_reload_file(File) :-
    must_be(nonvar, File),
    (   source_file_property(File, load_context(Module, _, Options)) -> true
    ;   Module = user, Options = []
    ),
    load_files(Module:File, [if(true)|Options]).

prolog:message(make(reload(Files))) -->
    { length(Files, Number) }, [ 'Make: reloading ~D files'-[Number] ].
prolog:message(make(done(_))) --> [ 'Make: finished' ].
