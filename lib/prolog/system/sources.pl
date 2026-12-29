/* The texts of a program: which are loaded and how that came about, and the
 * goals that wait for its start. */
:- module(system_sources,
          [source_file/1, source_file_property/2, unload_file/1, compiling/0, initialize/0,
           '$time_source_file'/3, '$load_context_module'/3, '$init_goal'/3]).
:- autoload(library(lists)).

/* '$source_file'(?File, -Facts) has the texts in the order in which they were
 * first loaded. What was only included has the fact included. */
source_file(File) :-
    (   var(File) -> Path = File
    ;   number(File) -> throw(error(type_error(string, File), context(system:source_file/1, _)))
    ;   ( atom(File) ; string(File) ), absolute_file_name(File, Path)
    ),
    '$source_file'(Path, Facts), \+ memberchk(included, Facts),
    memberchk(modified(Time), Facts), Time > 0.0.

source_file_property(File, Property) :-
    (   var(File) -> Path = File, '$source_file'(Path, Facts)
    ;   named(File, Path), '$source_file'(Path, Facts) -> true
    ),
    property(Property, Path, Facts).

/* A loaded text has an identity even if its name looks like an IRI.
 * Consult the source directory before asking a file handler for access. */
named(File, File) :- atom(File).
named(File, Path) :- absolute_file_name(File, Path, [file_type(prolog), access(read), file_errors(fail)]).
named(File, Path) :- ( atom(File) ; string(File) ), absolute_file_name(File, Path).

property(modified(Time), _, Facts) :- the(modified(Time), Facts).
property(source(file), _, _).
property(module(Module), _, Facts) :- the(module(Module), Facts).
property(load_context(Module, Where, Options), _, Facts) :-
    member(context(Module, Where, Options0), Facts),
    \+ module_property(Module, class(system)), remembered(Options0, Options).
property(includes(File, Time), _, Facts) :- member(includes(File, Time, _), Facts).
property(included_in(Master, Line), File, _) :-
    '$source_file'(Master, Facts), member(includes(File, _, Line), Facts).
property(derived_from(File, Time), _, Facts) :- the(derived_from(File, Time), Facts).
property(reloading, _, Facts) :- memberchk(reloading, Facts).
property(load_count(N), _, Facts) :- the(load_count(N), Facts).
property(number_of_clauses(N), File, Facts) :- \+ memberchk(included, Facts), '$source_clauses'(File, N).
property(loaded(Time), _, Facts) :- the(loaded(Time), Facts).

/* Of these facts there is one at most. */
the(Property, Facts) :-
    functor(Property, Name, Arity), functor(Fact, Name, Arity), memberchk(Fact, Facts), Property = Fact.

/* The options that say how a text is to be read and what is wanted of it. */
remembered(Options0, Options) :-
    findall(Option, ( member(Option, Options0), about_text(Option) ), Options1), msort(Options1, Options).
about_text(Option) :-
    compound(Option), functor(Option, Name, 1), memberchk(Name, [derived_from, dialect, encoding, imports, reexport]).

/* What the text of a file has defined goes away, but not what the program added
 * to it. A name that no text of the program has is no error. */
unload_file(Spec) :-
    (   var(Spec) -> throw(error(instantiation_error, context(system:unload_file/1, _)))
    ;   number(Spec) -> throw(error(type_error(string, Spec), context(system:unload_file/1, _)))
    ;   named(Spec, File), '$source_file'(File, _) -> '$unload_file'(File)
    ;   true
    ).

/* No text is ever compiled into a file of another kind. */
compiling :- fail.

/* '$init_goals'(-Goals) has all goals of initialization/1,2 as init(When, Goal,
 * Where). Those for the program run here. */
initialize :- '$init_goals'(Goals), started(Goals).
started([]).
started([init(When, _, _)|Goals]) :- When \== program, !, started(Goals).
started([init(_, Goal, Where)|Goals]) :-
    (   catch(Goal, Ball, true)
    ->  (   var(Ball) -> true
        ;   Ball = unwind(_) -> throw(Ball)
        ;   not_initialized(Ball, Goal, Where)
        )
    ;   not_initialized(failed, Goal, Where)
    ),
    started(Goals).
not_initialized(Reason, Goal, Where) :- throw(error(initialization_error(Reason, Goal, Where), _)).

/* The same facts in the form in which libraries that look at the loaded program ask
 * for them. */
'$time_source_file'(File, Time, user) :-
    '$source_file'(File, Facts), \+ memberchk(included, Facts), the(modified(Time), Facts).
'$load_context_module'(File, Module, Options) :-
    '$source_file'(File, Facts), property(load_context(Module, _, Options), File, Facts).

/* '$init_goal'(?When, ?Goal, ?Where): When is the text whose load the goal waits for, - if it
 * is not to wait, or when(Event). */
'$init_goal'(When, Goal, File:Line) :-
    '$init_goals'(Goals), member(init(When0, Goal, File:Line), Goals), waits_for(When0, File, When).
waits_for(after_load, File, When) :- !,
    (   '$source_file'(File, Facts), memberchk(included, Facts),
        property(included_in(Master, _), File, Facts) -> When = Master
    ;   When = File
    ).
waits_for(Event, _, When) :-
    (   memberchk(Event, [now, restore, restore_state]) -> When = - ; When = when(Event)   ).
