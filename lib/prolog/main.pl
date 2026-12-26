/* The entry of a script. main/0 hands the arguments of the command line to main/1, and
 * argv_options/3 splits them into options and the rest. */
:- module(prolog_main,
          [ main/0, argv_options/3, argv_options/4, argv_usage/1, cli_parse_debug_options/2,
            cli_debug_opt_type/3, cli_debug_opt_help/2, cli_debug_opt_meta/2,
            cli_enable_development_system/0
          ]).
:- autoload(library(aggregate), [aggregate_all/3]).
:- autoload(library(apply), [exclude/3]).
:- autoload(library(debug), [debug/1]).
:- autoload(library(error), [must_be/2, instantiation_error/1]).
:- autoload(library(lists), [append/3, member/2, list_to_set/2]).
:- autoload(library(option), [option/2]).

:- module_transparent main/0.
:- meta_predicate argv_options(:, -, -), argv_options(:, -, -, +), argv_usage(:).
:- multifile prolog:message//1, prolog:error_message//1, prolog:called_by/2.

/* What is called here without a goal in the program that says so. Tools that look for
 * the callers of a predicate ask for it. */
prolog:called_by(main, [main(_)]).
prolog:called_by(argv_options(_, _, _), [opt_type(_, _, _), opt_help(_, _), opt_meta(_, _)]).
prolog:called_by(argv_options(_, _, _, _), [opt_type(_, _, _), opt_help(_, _), opt_meta(_, _)]).

/* At a prompt Ctrl-C has its meaning already. As long as a transparent predicate does
 * not know who calls it, user is the module of main/1. */
main :-
    context_module(Context),
    (   Context == prolog_main -> Module = user ; Module = Context   ),
    current_prolog_flag(argv, Arguments),
    (   current_prolog_flag(break_level, _)
    ->  true
    ;   on_signal(int, _, prolog_main:interrupt)
    ),
    Module:main(Arguments).

interrupt(_) :- halt(1).

/* After main/1 the prompt comes instead of the end of the program. */
cli_enable_development_system :-
    on_signal(int, _, debug),
    set_prolog_flag(toplevel_goal, prolog).

/* Without declarations of options every --name is one. */
argv_options(Module:Arguments, Positional, Options) :-
    (   declared(Module, opt_type(_, _, _))
    ->  argv_options(Module:Arguments, Positional, Options, [on_error(halt(1))])
    ;   argv_untyped_options(Arguments, Rest, Found),
        Positional = Rest,
        Options = Found
    ).

argv_options(Module:Arguments, Positional, Options, Settings) :-
    (   option(on_error(halt(Status)), Settings)
    ->  catch(split(Arguments, Module, Settings, Rest, Found), error(Formal, Context),
              ( print_message(error, error(Formal, Context)), halt(Status) ))
    ;   split(Arguments, Module, Settings, Rest, Found)
    ),
    Positional = Rest,
    Options = Found.

split(Arguments, Module, Settings, Positional, Options) :-
    (   nonvar(Arguments), Arguments = [Argument], asks_for_help(Module, Argument)
    ->  argv_usage(Module:debug),
        halt(0)
    ;   opt_parse(Arguments, Positional, Options, Module, Settings)
    ).

/* What the program says about its options. It need not say everything. */
declared(Module, Head) :-
    functor(Head, Name, Arity),
    current_predicate(Module:Name/Arity),
    Module:Head.

declared_type(Module, Flag, Name, Type) :-
    declared(Module, opt_type(Flag, Name, Type)),
    !,
    (   var(Type) -> instantiation_error(Type) ; true   ).

asks_for_help(Module, Argument) :-
    (   atom_concat(--, Flag, Argument)
    ->  \+ atom_length(Flag, 1)
    ;   atom_concat(-, Flag, Argument), atom_length(Flag, 1)
    ),
    help_flag(Module, Flag),
    !.

help_flag(Module, Flag) :-
    (   declared(Module, opt_type(_, help, boolean))
    ->  declared(Module, opt_type(Flag, help, boolean))
    ;   member(Flag, [h, ?, help])
    ).

argv_untyped_options([], Positional, Options) =>
    Positional = [], Options = [].
argv_untyped_options([--|Rest], Positional, Options) =>
    Positional = Rest, Options = [].
argv_untyped_options([Argument|Rest], Positional, Options) =>
    (   sub_atom(Argument, 0, _, After, --)
    ->  sub_atom(Argument, _, After, 0, Text),
        untyped(Text, Option),
        Options = [Option|More],
        argv_untyped_options(Rest, Positional, More)
    ;   Positional = [Argument|Others],
        argv_untyped_options(Rest, Others, Options)
    ).

untyped(Text, Option) :-
    (   with_value(Text, Flag, Word)
    ->  ( atom_number(Word, Value) -> true ; Value = Word )
    ;   atom_concat('no-', Flag, Text)
    ->  Value = false
    ;   Flag = Text, Value = true
    ),
    underscored(Flag, Name),
    Option =.. [Name, Value].

with_value(Text, Flag, Word) :-
    sub_atom(Text, Before, _, After, =),
    !,
    sub_atom(Text, 0, Before, _, Flag),
    sub_atom(Text, _, After, 0, Word).

/* Users may write - between the words of a name. */
underscored(Text, Flag) :-
    atomic_list_concat(Words, -, Text),
    atomic_list_concat(Words, '_', Flag).

opt_parse([], Positional, Options, _, _) =>
    Positional = [], Options = [].
opt_parse([--|Rest], Positional, Options, _, _) =>
    Positional = Rest, Options = [].
opt_parse([Argument|Rest], Positional, Options, Module, Settings) =>
    (   taken(Argument, Rest, Later, Module, Settings, Found, Passed)
    ->  append(Found, More, Options),
        append(Passed, Others, Positional),
        opt_parse(Later, Others, More, Module, Settings)
    ;   option(options_after_arguments(false), Settings)
    ->  Positional = [Argument|Rest], Options = []
    ;   Positional = [Argument|Others],
        opt_parse(Rest, Others, Options, Module, Settings)
    ).

/* The options in an argument, which may take the next one as their value, and what of
 * it is passed on because nobody knows it. */
taken(Argument, Rest, Later, Module, Settings, Found, Passed) :-
    atom_concat(--, Text, Argument),
    !,
    (   with_value(Text, Written, Word)
    ->  Later = Rest,
        underscored(Written, Flag),
        (   declared_type(Module, Flag, Name, Type)
        ->  value(Type, Word, Text, Value),
            Passed = []
        ;   passed(Module:Written, Settings),
            Passed = [Argument]
        )
    ;   underscored(Text, Flag),
        (   declared_type(Module, Flag, Name, Type)
        ->  long_value(Type, Flag, Rest, Later, Value),
            Passed = []
        ;   negated(Module, Flag, Name, Value)
        ->  Later = Rest,
            Passed = []
        ;   passed(Module:Flag, Settings),
            Later = Rest,
            atom_concat(--, Flag, Word),
            Passed = [Word]
        )
    ),
    (   Passed == []
    ->  Option =.. [Name, Value],
        Found = [Option]
    ;   Found = []
    ).
taken(Argument, Rest, Later, Module, Settings, Found, Passed) :-
    atom_concat(-, Text, Argument),
    Text \== '',
    atom_chars(Text, Flags),
    short(Flags, Rest, Later, Module, Settings, Found, Unknown),
    (   Unknown == []
    ->  Passed = []
    ;   atom_chars(Word, [-|Unknown]),
        Passed = [Word]
    ).

passed(Flag, Settings) :-
    (   option(unknown_option(pass), Settings) -> true ; refused(unknown_option(Flag))   ).

refused(Error) :- throw(error(opt_error(Error), _)).

long_value(Type, Flag, Rest, Later, Value) :-
    (   switch(Type, Value)
    ->  Later = Rest
    ;   next_value(Type, Flag, Rest, Later, Value)
    ).

next_value(Type, Flag, Rest, Later, Value) :-
    (   Rest = [Word|Later]
    ->  value(Type, Word, Flag, Value)
    ;   refused(missing_value(Flag, Type))
    ).

/* A flag of one letter takes a value unless it is nothing but a switch. The rest of
 * its word is that value, or else more flags. */
short([], Rest, Later, _, _, Found, Unknown) :-
    Later = Rest, Found = [], Unknown = [].
short([Flag|Flags], Rest, Later, Module, Settings, Found, Unknown) :-
    (   declared_type(Module, Flag, Name, Type)
    ->  (   Type = (_|_)
        ->  Takes = true
        ;   switch(Type, Value)
        ->  Takes = false
        ;   Takes = true
        ),
        (   Takes == false
        ->  short(Flags, Rest, Later, Module, Settings, More, Unknown)
        ;   Flags == []
        ->  next_value(Type, Flag, Rest, Later, Value),
            More = [], Unknown = []
        ;   atom_chars(Word, Flags),
            value(Type, Word, Flag, Value),
            Later = Rest, More = [], Unknown = []
        ),
        Option =.. [Name, Value],
        Found = [Option|More]
    ;   passed(Module:Flag, Settings),
        Unknown = [Flag|Others],
        short(Flags, Rest, Later, Module, Settings, Found, Others)
    ).

/* What a flag without a value means, if it can have none. */
switch(boolean, Value) => Value = true.
switch(boolean(Default), Value) => Value = Default.
switch((A|B), Value) => ( switch(A, Value) -> true ; switch(B, Value) ).
switch(_, _) => fail.

negated(Module, Flag, Name, Value) :-
    (   atom_concat(no_, Positive, Flag) ; atom_concat(no, Positive, Flag)   ),
    declared_type(Module, Positive, Name, Type),
    switch(Type, Default),
    !,
    must_be(boolean, Default),
    (   Default == true -> Value = false ; Value = true   ).

value(Type, Word, Shown, Value) :-
    (   converted(Type, Word, Value0)
    ->  Value = Value0
    ;   refused(value_type(Shown, Type, Word))
    ).

converted((A|B), Word, Value) => ( converted(A, Word, Value) -> true ; converted(B, Word, Value) ).
converted(boolean, Word, Value) => truth(Word, Value).
converted(boolean(_), Word, Value) => truth(Word, Value).
converted(integer, Word, Value) => atom_number(Word, Value), integer(Value).
converted(nonneg, Word, Value) => converted(integer, Word, Value), Value >= 0.
converted(natural, Word, Value) => converted(integer, Word, Value), Value >= 1.
converted(number, Word, Value) => atom_number(Word, Value).
converted(float, Word, Value) => atom_number(Word, Number), Value is float(Number).
converted(between(Low, High), Word, Value) =>
    (   ( float(Low) ; float(High) )
    ->  converted(float, Word, Value)
    ;   converted(integer, Word, Value)
    ),
    Value >= Low, Value =< High.
converted(atom, Word, Value) => atom_string(Value, Word).
converted(oneof(Words), Word, Value) => atom_string(Value, Word), memberchk(Value, Words).
converted(string, Word, Value) => atom_string(Word, Value).
converted(file, Word, Value) => prolog_to_os_filename(Value, Word).
converted(file(Access), Word, Value) =>
    prolog_to_os_filename(Value, Word),
    (   ( Word == (-) ; access_file(Value, Access) )
    ->  true
    ;   refused(access_file(Value, Access))
    ).
converted(directory, Word, Value) => prolog_to_os_filename(Value, Word).
converted(directory(Access), Word, Value) =>
    prolog_to_os_filename(Value, Word),
    access_directory(Value, Access).
converted(term, Word, Value) => term_string(Value, Word, []).
converted(term(Options), Word, Value) =>
    term_string(Term, Word, Options),
    (   option(variable_names(Bindings), Options) -> Value = Term-Bindings ; Value = Term   ).
converted(_, _, _) => fail.

truth(Word, Value) :-
    atom_string(Atom, Word),
    (   memberchk(Atom, [true, 'True', 'TRUE', on, 'On', yes, 'Yes', '1'])
    ->  Value = true
    ;   memberchk(Atom, [false, 'False', 'FALSE', off, 'Off', no, 'No', '0']),
        Value = false
    ).

access_directory(Directory, read) => exists_directory(Directory), access_file(Directory, read).
access_directory(Directory, write) => exists_directory(Directory), access_file(Directory, write).
access_directory(Directory, create) =>
    (   exists_directory(Directory)
    ->  access_file(Directory, write)
    ;   \+ exists_file(Directory),
        file_directory_name(Directory, Parent),
        access_directory(Parent, write)
    ).

prolog:error_message(opt_error(Error)) --> opt_error(Error).

opt_error(unknown_option(Module:Flag)) -->
    { (   help_flag(Module, Help) -> true ; Help = h   ) },
    [ 'Unknown option: ' ], flag(Flag), [ ' (' ], flag(Help), [ ' for help)' ].
opt_error(missing_value(Flag, Type)) -->
    [ 'Option ' ], flag(Flag), [ ' requires an argument (of type ' ],
    [ ansi(code, '~p', [Type]), ')' ].
opt_error(value_type(Flag, Type, Word)) -->
    [ 'Option ' ], flag(Flag), [ ' requires' ], wanted(Type),
    [ ' (found ', ansi(code, '~w', [Word]), ')' ].
opt_error(access_file(File, Access)) -->
    { access(Access, Text) },
    [ Text-[File] ].
opt_error(multiple_types(Name, Types)) -->
    [ 'Option ~q has several types: '-[Name] ], listed(Types).

access(read, 'Cannot access file ~w for reading').
access(write, 'Cannot access file ~w for writing').
access(append, 'Cannot access file ~w for writing').
access(execute, 'Cannot access file ~w for executing').
access(exist, 'File ~w does not exist').

wanted((A|B)) ==> wanted(A), [ ' or' ], wanted(B).
wanted(oneof([Word])) ==> [ ' ' ], listed([Word]).
wanted(oneof(Words)) ==> [ ' one of ' ], listed(Words).
wanted(between(Low, High)) ==>
    [ ' a number ', ansi(code, '~w', [Low]), '..', ansi(code, '~w', [High]) ].
wanted(nonneg) ==> [ ' a non-negative integer' ].
wanted(natural) ==> [ ' a positive integer (>= 1)' ].
wanted(Type) ==> [ ' an argument of type ', ansi(code, '~w', [Type]) ].

listed([]) ==> [].
listed([Word]) ==> [ ansi(code, '~w', [Word]) ].
listed([Word|Words]) ==> [ ansi(code, '~w', [Word]), ', ' ], listed(Words).

flag(Flag) --> { atom_length(Flag, 1) }, !, [ ansi(bold, '-~w', [Flag]) ].
flag(Flag) --> [ ansi(bold, '--~w', [Flag]) ].

/* The help text: what the program says first, the command, its options and what the
 * program says after them. */
argv_usage(Module:Level) :-
    known_options(Module, Options),
    forall(( member(option(Name, _, Types), Options), Types = [_, _|_] ),
           print_message(warning, error(opt_error(multiple_types(Name, Types)), _))),
    print_message(Level, opt_usage(Module)).

prolog:message(opt_usage(Module)) --> usage(Module).

usage(Module) -->
    { command(Command) },
    (   section(Module, header) -> [ nl, nl ] ; []   ),
    [ ansi(comment, 'Usage:', []), ' ' ],
    (   { declared(Module, opt_help(help(usage), Text)) }
    ->  [ ' ~w'-[Command] ], program_text(Text, Module)
    ;   [ '~w [options]'-[Command] ]
    ),
    [ nl, nl, ansi(comment, 'Options:', []) ],
    { findall(entry(Flags, Width, Lines), entry(Module, Flags, Width, Lines), Entries),
      aggregate_all(max(Width), member(entry(_, Width, _), Entries), Widest),
      Column is min(Widest, 30) + 1
    },
    entries(Entries, Column),
    (   { declared(Module, opt_help(help(footer), _)) }
    ->  [ nl, nl ], section(Module, footer)
    ;   []
    ).

section(Module, Name) -->
    { declared(Module, opt_help(help(Name), Text)) },
    !,
    program_text(Text, Module).

/* A string, or a list as print_message_lines/3 takes it. In the list \Rule stands for
 * what this grammar rule of the program gives. */
program_text(Text, Module) -->
    (   { is_list(Text) } -> elements(Text, Module) ; [ '~w'-[Text] ]   ).

elements([], _) --> [].
elements([\Rule|Elements], Module) --> !, call(Module:Rule), elements(Elements, Module).
elements([Element|Elements], Module) --> [ Element ], elements(Elements, Module).

/* The words of the command line up to the script. The program may have changed its
 * directory since, so the base name must do. */
command(Command) :-
    current_prolog_flag(os_argv, [Program|Words]),
    (   append(Before, [Script|_], Words), is_script(Script)
    ->  append(Before, [Script], Shown)
    ;   Shown = []
    ),
    atomic_list_concat([Program|Shown], ' ', Command).

is_script(Word) :-
    file_base_name(Word, Base),
    source_file(File),
    file_base_name(File, Name),
    (   Name == Base ; file_name_extension(Base, _, Name)   ),
    !.

/* The options in the order of their first flags, each with all its flags and types */
known_options(Module, Options) :-
    findall(known(Name, Flag, Type), declared(Module, opt_type(Flag, Name, Type)), Known),
    findall(Name, member(known(Name, _, _), Known), All),
    list_to_set(All, Names),
    findall(option(Name, Flags, Types),
            ( member(Name, Names),
              findall(Flag, member(known(Name, Flag, _), Known), Flags),
              findall(Type, member(known(Name, _, Type), Known), Several),
              sort(Several, Types)
            ),
            Options).

entry(Module, Flags, Width, Text) :-
    (   \+ declared(Module, opt_type(_, help, boolean)),
        phrase(flags([h, ?, help], boolean, _), Flags),
        (   declared(Module, opt_help(help, Text)) -> true ; Text = "Show this help message and exit"   )
    ;   known_options(Module, Options),
        member(option(Name, All, [Type|_]), Options),
        findall(Flag, ( member(Flag, All), atom_length(Flag, 1) ), Letters),
        findall(Flag, ( member(Flag, All), \+ atom_length(Flag, 1) ), Words),
        append(Letters, Words, Ordered),
        (   declared(Module, opt_meta(Name, Meta)) -> true ; meta(Type, Meta)   ),
        phrase(flags(Ordered, Type, Meta), Flags),
        (   declared(Module, opt_help(Name, Text)) -> true ; Text = ""   )
    ),
    with_output_to(string(_), ( written(Flags), line_position(current_output, Width) )).

written([]).
written([Element|Elements]) :-
    (   Element = ansi(_, Format, Arguments) -> format(Format, Arguments) ; write(Element)   ),
    written(Elements).

meta(oneof(Words), Meta) :-
    !,
    atomic_list_concat(Words, ',', Listed),
    atomic_list_concat(['{', Listed, '}'], Meta).
meta(Type, Meta) :-
    functor(Type, Name, _),
    upcase_atom(Name, Meta).

flags([Flag|Flags], Type, Meta) -->
    flag(Flag), place(Type, Flag, Meta),
    (   { Flags == [] } -> [] ; [ ', ' ], flags(Flags, Type, Meta)   ).

/* The place of the value of a flag */
place(boolean, _, _) --> !, [].
place(boolean(_), _, _) --> !, [].
place(Type, Flag, Meta) -->
    { switch(Type, _) },
    !,
    (   { atom_length(Flag, 1) }
    ->  [ ' ', ansi(var, '[~w]', [Meta]) ]
    ;   [ '[=', ansi(var, '~w', [Meta]), ']' ]
    ).
place(_, Flag, Meta) -->
    (   { atom_length(Flag, 1) } -> [ ' ' ] ; [ = ]   ),
    [ ansi(var, '~w', [Meta]) ].

/* What the options mean stands in a column of its own, if need be on the next line. */
entries([], _) --> [].
entries([entry(Flags, Width, Text)|Entries], Column) -->
    { Missing is Column - Width },
    [ nl ], Flags,
    (   { Missing > 0 } -> [ '~*c'-[Missing, 0' ] ] ; [ nl, '~*c'-[Column, 0' ] ]   ),
    meaning(Text, Column),
    entries(Entries, Column).

/* A list holds its lines already, and one line alone is followed by a blank one. A text
 * that fits is not touched. */
meaning([Line], _) ==> [ '~w'-[Line], nl ].
meaning([Line|Lines], Column) ==> lines([Line|Lines], Column).
meaning(Text, Column) ==>
    { catch(tty_size(_, Columns), error(_, _), fail) -> true ; Columns = 80 },
    { Room is Columns - 3 - Column, string_length(Text, Length) },
    (   { Length =< Room }
    ->  [ '~w'-[Text] ]
    ;   { split_string(Text, " \t\r\n", " \t\r\n", Parts),
          exclude(==(""), Parts, Words),
          filled(Words, Room, Lines)
        },
        lines(Lines, Column)
    ).

lines([], _) --> [].
lines([Line|Lines], Column) -->
    [ '~w'-[Line] ],
    (   { Lines == [] } -> [] ; [ nl, '~*c'-[Column, 0' ] ], lines(Lines, Column)   ).

filled([], _, []).
filled([Word|Words], Room, [Line|Lines]) :-
    string_length(Word, Length),
    beside(Words, Length, Room, Beside, Rest),
    atomic_list_concat([Word|Beside], ' ', Line),
    filled(Rest, Room, Lines).

beside([Word|Words], Used, Room, Beside, Rest) :-
    string_length(Word, Length),
    Now is Used + 1 + Length,
    Now =< Room,
    !,
    Beside = [Word|More],
    beside(Words, Now, Room, More, Rest).
beside(Rest, _, _, [], Rest).

/* Options that a program can offer besides its own */
cli_debug_opt_type(debug, debug, string).
cli_debug_opt_type(spy, spy, string).
cli_debug_opt_type(gspy, gspy, string).
cli_debug_opt_type(interactive, interactive, boolean).

cli_debug_opt_help(debug, "Print the messages of debug/3 on these topics, which are separated by ;").
cli_debug_opt_help(spy, "Stop at these predicates, such as m:p/2, which are separated by ;").
cli_debug_opt_help(gspy, "As --spy, with the graphical debugger").
cli_debug_opt_help(interactive, "Start the prompt after main/1").

cli_debug_opt_meta(debug, 'TOPICS').
cli_debug_opt_meta(spy, 'PREDICATES').
cli_debug_opt_meta(gspy, 'PREDICATES').

cli_parse_debug_options(Options, Rest) :-
    must_be(list, Options),
    debug_options(Options, Rest).

debug_options([], []).
debug_options([Option|Options], Rest) :-
    (   nonvar(Option), debug_option(Option) -> Rest = More ; Rest = [Option|More]   ),
    debug_options(Options, More).

debug_option(debug(Text)) :-
    split_string(Text, ";", "", Parts),
    forall(member(Part, Parts), ( term_to_atom(Topic, Part), debug(Topic) )).
debug_option(spy(Text)) :- forall(indicator(Text, Indicator), spy(Indicator)).
debug_option(gspy(Text)) :- forall(indicator(Text, Indicator), tspy(Indicator)).
debug_option(interactive(Wanted)) :- Wanted == true, cli_enable_development_system.

indicator(Text, Indicator) :-
    split_string(Text, ";", "", Parts),
    member(Part, Parts),
    (   catch(term_to_atom(Indicator, Part), error(syntax_error(_), _), fail),
        strip_module(Indicator, _, Plain),
        nonvar(Plain), Plain = Name/Arity, atom(Name), integer(Arity)
    ->  true
    ;   format(user_error, 'Invalid predicate indicator: ~q~n', [Part]),
        halt(1)
    ).
