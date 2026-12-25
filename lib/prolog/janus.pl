:- module(janus, [py_call/1, py_call/2, py_call/3, py_iter/2, py_iter/3, py_setattr/3,
    py_func/3, py_func/4, py_dot/3, py_dot/4, py_is_object/1, py_is_dict/1, py_with_gil/1,
    py_object_dir/2, py_object_dict/2, py_obj_dir/2, py_obj_dict/2, py_type/2, py_isinstance/2,
    py_module_exists/1, py_hasattr/2, py_import/2, py_module/2, py_initialize/3,
    py_lib_dirs/1, py_add_lib_dir/1, py_add_lib_dir/2, py_pp/1, py_pp/2, py_pp/3, py_version/0,
    values/3, keys/2, key/2, items/2,
    op(200, fy, @), op(50, fx, #)]).
:- autoload(library(error), [must_be/2, type_error/2, domain_error/2]).
:- autoload(library(lists), [append/3, last/2, member/2]).
:- autoload(library(terms), [mapsubterms/3]).

/* Calls to Python. The conversions between terms and Python's objects are native
   ('$py_call'/3); everything else is said here in terms of calls. An error in Python is
   python_error(Class, Object); where Python code was running, the context of the error holds
   python_stack(Traceback). */

:- multifile prolog:error_message//1, prolog:message_context//1, prolog:message//1.
:- create_prolog_flag(py_backtrace, true, [type(boolean), keep(true)]).
:- create_prolog_flag(py_backtrace_depth, 4, [type(integer), keep(true)]).
:- create_prolog_flag(py_argv, [], [type(term), keep(true)]).

py_call(Call) :- called(Call, _, [py_object(true)], py_call/1).
py_call(Call, Result) :- called(Call, Result, [], py_call/2).
py_call(Call, Result, Options) :- called(Call, Result, Options, py_call/3).

/* Calls that need no look at names go the short way. */
called(Module:Part, Result, Options, Caller) =>
    (   atom(Module), plain(Module) -> run(Module:Part, Result, Options, Caller)
    ;   ready(Module:Part, Call), run(Call, Result, Options, Caller)   ).
called(Call, Result, Options, Caller), compound(Call), plain(builtins) =>
    run(Call, Result, Options, Caller).
called(Call, Result, Options, Caller) =>
    ready(Call, Call1),
    run(Call1, Result, Options, Caller).

run(Call, Result, Options, Caller) :-
    catch('$py_call'(Call, Result, Options), error(Formal, Context), failed(Formal, Context, Caller)).

failed(python_error(Class, Object), _, _) =>
    '$py_call'(Object:'__traceback__', Stack, [py_object(true)]),
    (   Stack = @(none) -> true ; Context = context(_, python_stack(Stack))   ),
    throw(error(python_error(Class, Object), Context)).
failed(Formal, context(_:'$py_call'/_, Message), Caller) =>
    throw(error(Formal, context(janus:Caller, Message))).
failed(Formal, Context, _) => throw(error(Formal, Context)).

/* What a call starts from: seen(Module) are the names of modules that calls have used, plain
   ones as long as no alias(Name, Object) gives a module another name. The first call finishes
   the setting up of Python. */
:- dynamic plain/1, seen/1, alias/2, started/0, environment/1, source/2.

ready(Call, Call1) :-
    root(Call, Root),
    (   seen(Root) -> true ; first(Root)   ),
    (   alias(_, _), acyclic_term(Call) -> known_modules(Call, Call1) ; Call1 = Call   ).

root(Call, Root) :-
    (   nonvar(Call), Call = Target:_ -> true ; Target = Call   ),
    (   atom(Target) -> Root = Target ; Root = builtins   ).

first(Root) :-
    (   started -> true ; assertz(started), arguments, virtual_environment   ),
    assertz(seen(Root)),
    (   alias(_, _) -> true ; assertz(plain(Root))   ).

/* Names in the place of a module, in the call and in every eval(Call) of its arguments. */
known_modules(Call, Call) :- var(Call), !.
known_modules(Target:Part, Call) :- !,
    Call = Target1:Part1,
    known_target(Target, Target1), known_parts(Part, Part1).
known_modules(Target, Target1) :- known_target(Target, Target1).
known_target(Name, Object) :- atom(Name), alias(Name, Object), !.
known_target(Call, Call1) :- known_arguments(Call, Call1).
known_parts(Part, Part) :- var(Part), !.
known_parts(Part:Parts, Part1:Parts1) :- !, known_arguments(Part, Part1), known_parts(Parts, Parts1).
known_parts(Part, Part1) :- known_arguments(Part, Part1).
known_arguments(Call, Call1) :- mapsubterms(known_argument, Call, Call1).
known_argument(eval(Call), eval(Call1)) :- known_modules(Call, Call1).
known_argument(#(Text), #(Text)).
known_argument(string(Text), string(Text)).

/* The arguments of the program as Python's own start has them: the first is the program. */
arguments :- current_prolog_flag(py_argv, [Program|Arguments]), !, arguments(Program, Arguments).
arguments.
arguments(Program, Arguments) :-
    set(sys, orig_argv, [Program|Arguments]), set(sys, argv, Arguments).

set(Target, Name, Value) :- run(setattr(eval(Target), Name, Value), _, [], py_call/2).

/* The interpreter that starts within a program does not see that a virtual environment is
   active, so its packages take the place of the installed ones here. */
virtual_environment :-
    getenv('VIRTUAL_ENV', Directory), Directory \== '',
    atomic_list_concat([Directory, '/pyvenv.cfg'], Configuration), exists_file(Configuration), !,
    set(sys, prefix, Directory),
    run(sys:path, Path, [], py_call/2),
    (   getenv('PYTHONPATH', Places) -> atomic_list_concat(Personal, :, Places) ; Personal = []   ),
    findall(Place, ( member(Place, Path), kept(Place, Personal) ), Kept),
    run(sys:version_info:major, Major, [], py_call/2),
    run(sys:version_info:minor, Minor, [], py_call/2),
    format(atom(Packages), '~w/lib/python~w.~w/site-packages', [Directory, Major, Minor]),
    append(Kept, [Packages], Path1),
    set(sys, path, Path1),
    assertz(environment(Directory)),
    (   exists_directory(Packages) -> true
    ;   print_message(warning, python(no_packages(Directory, Packages)))   ).
virtual_environment.
kept(Place, _) :-
    file_base_name(Place, Name), \+ memberchk(Name, ['site-packages', 'dist-packages']), !.
kept(Place, Personal) :- memberchk(Place, Personal).

py_initialize(_, _, _) :- started, !.
py_initialize(Program, Arguments, _) :-
    text(Program),
    must_be(list, Arguments),
    forall(member(Argument, Arguments), text(Argument)),
    assertz(started),
    (   Arguments = [First|Rest] -> arguments(First, Rest) ; arguments   ),
    virtual_environment.
text(Text) :- ( atom(Text) ; string(Text) ), !.
text(Text) :- must_be(string, Text).

/* The values of an iterator one by one. The next one is always known before a value is
   given, so the last value leaves no choice. An error that comes with the next one waits
   until that is asked for. */
py_iter(Iterator, Value) :- iterated(Iterator, Value, [], py_iter/2).
py_iter(Iterator, Value, Options) :- iterated(Iterator, Value, Options, py_iter/3).

iterated(Iterator, Value, Options, Caller) :-
    ready(Iterator, Iterator1),
    run(zip(eval(Iterator1)), Values, [py_object(true)], Caller),
    compound_name_arity(End, -, 0),
    next_value(Values, End, Options, Next),
    value(Next, Values, End, Options, Caller, Value).

next_value(Values, End, Options, Next) :-
    catch('$py_call'(next(Values, End), Answer, Options), error(Formal, Context), true),
    (   nonvar(Formal) -> Next = error(Formal, Context)
    ;   Answer = -(Value) -> Next = value(Value)
    ;   Next = none   ).

value(value(This), Values, End, Options, Caller, Value) :-
    next_value(Values, End, Options, Next),
    value(Next, This, Values, End, Options, Caller, Value).
value(error(Formal, Context), _, _, _, Caller, _) :- failed(Formal, Context, Caller).
value(none, This, _, _, _, _, Value) :- !, Value = This.
value(_, This, _, _, _, _, This).
value(Next, _, Values, End, Options, Caller, Value) :-
    value(Next, Values, End, Options, Caller, Value).

py_setattr(Target, Name, Value) :-
    ready(Target, Target1),
    (   atom(Name) -> true
    ;   run(Target1, _, [py_object(true)], py_setattr/3),
        (   var(Name) -> Formal = instantiation_error ; Formal = type_error(atom, Name)   ),
        throw(error(Formal, context(janus:py_setattr/3, _)))   ),
    (   alias(_, _), acyclic_term(Value) -> known_arguments(Value, Value1) ; Value1 = Value   ),
    run(setattr(eval(Target1), Name, Value1), _, [], py_setattr/3).

py_func(Module, Function, Result) :- py_call(Module:Function, Result).
py_func(Module, Function, Result, Options) :- py_call(Module:Function, Result, Options).
py_dot(Object, Part, Result) :- py_call(Object:Part, Result).
py_dot(Object, Part, Result, Options) :- py_call(Object:Part, Result, Options).

py_is_object(Term) :- '$py_is_object'(Term).

/* There are no other threads to be kept out. */
:- meta_predicate py_with_gil(0).
py_with_gil(Goal) :- once(Goal).

/* A dict of Python is a dict here, {Key:Value, ...} or, if it is empty, py({}). */
py_is_dict(Dict), is_dict(Dict) => true.
py_is_dict({Pairs}) => is_kv(Pairs).
py_is_dict(py({})) => true.
py_is_dict(py({Pairs})) => is_kv(Pairs).

is_kv((Key:Value, Pairs)) => ground(Key:Value), is_kv(Pairs).
is_kv(Key:Value) => ground(Key:Value).

keys(Dict, Keys), is_dict(Dict) => dict_pairs(Dict, _, Pairs), firsts(Pairs, Keys).
keys({Pairs}, Keys) => comma_dict_keys(Pairs, Keys).
keys(py({}), Keys) => Keys = [].
keys(py({Pairs}), Keys) => comma_dict_keys(Pairs, Keys).
firsts([], []).
firsts([Key-_|Pairs], [Key|Keys]) :- firsts(Pairs, Keys).
comma_dict_keys((Key:_, Pairs), Keys) => Keys = [Key|Keys1], comma_dict_keys(Pairs, Keys1).
comma_dict_keys(Key:_, Keys) => Keys = [Key].

items(Dict, Items), is_dict(Dict) => dict_pairs(Dict, _, Pairs), with_colons(Pairs, Items).
items({Pairs}, Items) => comma_dict_items(Pairs, Items).
items(py({}), Items) => Items = [].
items(py({Pairs}), Items) => comma_dict_items(Pairs, Items).
with_colons([], []).
with_colons([Key-Value|Pairs], [Key:Value|Items]) :- with_colons(Pairs, Items).
comma_dict_items((Key:Value, Pairs), Items) =>
    Items = [Key:Value|Items1], comma_dict_items(Pairs, Items1).
comma_dict_items(Key:Value, Items) => Items = [Key:Value].

key(Dict, Key), is_dict(Dict) => get_dict(Key, Dict, _).
key({Pairs}, Key) => comma_dict_key(Pairs, Key).
key(py({}), _) => fail.
key(py({Pairs}), Key) => comma_dict_key(Pairs, Key).
comma_dict_key(Pairs, Key) :- nonvar(Key), !,
    comma_member(Pair, Pairs), Pair = Key1:_, Key1 == Key, !.
comma_dict_key(Pairs, Key) :- comma_member(Key:_, Pairs).

comma_member(X, Pairs) :- nonvar(Pairs), Pairs = (Pair, Rest), !, comma_member(X, Pair, Rest).
comma_member(X, X).
comma_member(X, X, _).
comma_member(X, _, Rest) :- comma_member(X, Rest).

values(Dict, Key, Value), is_dict(Dict), atom(Key) => get_dict(Key, Dict, Value).
values(Dict, Path, Value), is_dict(Dict), is_list(Path) => path_value(Path, Dict, Value).
values({Pairs}, Key, Value), atom(Key) => comma_value(Key, Pairs, Value).
values({Pairs}, [], Value) => Value = Pairs.
values({Pairs}, Path, Value), is_list(Path) => path_value(Path, {Pairs}, Value).
values(py({}), Path, Value), ( atom(Path) ; is_list(Path) ) => Path == [], Value = py({}).
values(py({Pairs}), Path, Value), ( atom(Path) ; is_list(Path) ) => values({Pairs}, Path, Value).

path_value([], Value, Value).
path_value([Key|Path], Dict, Value) :- key_value(Dict, Key, Value1), path_value(Path, Value1, Value).

key_value({Pairs}, Key, Value) => comma_value(Key, Pairs, Value).
key_value(py({Pairs}), Key, Value) => comma_value(Key, Pairs, Value).
key_value(Dict, Key, Value) => get_dict(Key, Dict, Value).

/* Of a key that is written twice the last value counts, as in Python. */
comma_value(Key, Pairs, Value), var(Key) => comma_member(Key:Value, Pairs).
comma_value(Key, (Key1:Value1, Pairs), Value) =>
    (   Key1 == Key, \+ comma_dict_key(Pairs, Key) -> Value = Value1
    ;   comma_value(Key, Pairs, Value)   ).
comma_value(Key, Key1:Value1, Value) => Key1 == Key, Value = Value1.

/* What is there. */
py_object_dir(Object, Names) :- py_call(Object:'__dir__'(), Names).
py_object_dict(Object, Dict) :- py_call(Object:'__dict__', Dict).
py_obj_dir(Object, Names) :- py_object_dir(Object, Names).
py_obj_dict(Object, Dict) :- py_object_dict(Object, Dict).

py_type(Object, Type) :- py_call(type(Object):'__name__', Type).
py_isinstance(Object, Type) :-
    (   nonvar(Type), Type = _:_ -> Class = Type ; Class = builtins:Type   ),
    py_call(isinstance(Object, eval(Class)), @(true)).

py_hasattr(Object, Name) :- var(Name), !, py_object_dir(Object, Names), member(Name, Names).
py_hasattr(Object, Name) :-
    must_be(atom, Name),
    (   atom(Object) -> From = eval(Object) ; From = Object   ),
    py_call(hasattr(From, Name), @(true)).

py_module_exists(Module) :-
    must_be(atom, Module),
    (   loaded(Module) -> true
    ;   run('importlib.util':find_spec(Module), Found, [py_object(true)], py_call/2),
        Found \== @(none)   ).
loaded(Module) :- run(sys:modules:'__contains__'(Module), @(true), [], py_call/2).

/* Modules under a name of the program's choice, by default the last part of their own. */
py_import(Module, Options) :-
    ready(builtins, _),
    split_string(Module, ".", "", Parts), last(Parts, Last), atom_string(Name, Last),
    '$option_values'(Options, [as-atom], [As], py_import/2),
    must_be(atom, Module),
    (   As = Name -> true ; true   ),
    (   taken(As)
    ->  throw(error(permission_error(import_as, py_module, As), context(janus:py_import/2, _)))
    ;   true   ),
    run(Module, Object, [py_object(true)], py_import/2),
    (   As == Module -> assertz(seen(As)) ; assertz(alias(As, Object)), retractall(plain(_))   ).
taken(Name) :- alias(Name, _), !.
taken(Name) :- seen(Name), loaded(Name).

/* A module from its text. It is known to Python while the text runs, as an imported one is,
   and the one before it comes back if that raises an error. */
py_module(Module, Source) :-
    ready(builtins, _),
    (   ground(Module-Source), source(Module, Source), loaded(Module) -> true
    ;   Specification = eval('importlib.machinery':'ModuleSpec'(Module, @(none))),
        run('importlib.util':module_from_spec(Specification), New, [py_object(true)], py_call/1),
        run(sys:modules:get(Module), Old, [py_object(true)], py_call/1),
        place_module(Module, New),
        catch(run(exec(Source, eval(New:'__dict__')), _, [], py_call/1), Error,
              ( place_module(Module, Old), throw(Error) )),
        transaction(( retractall(source(Module, _)), assertz(source(Module, Source)) ))
    ).
place_module(Module, @(none)) :- !, run(sys:modules:pop(Module), _, [py_object(true)], py_call/1).
place_module(Module, Object) :- run(sys:modules:'__setitem__'(Module, Object), _, [], py_call/1).

/* Where Python looks for modules. */
py_lib_dirs(Directories) :-
    ready(sys, _), run(sys:path, Path, [], py_call/2),
    findall(Directory, ( member(Place, Path), prolog_to_os_filename(Directory, Place) ), Found),
    Directories = Found.

py_add_lib_dir(Directory) :- py_add_lib_dir(Directory, last).
py_add_lib_dir(Directory, Where) :-
    (   var(Directory) -> must_be(nonvar, Directory)
    ;   var(Where) -> must_be(nonvar, Where)
    ;   memberchk(Where, [first, last]) -> true
    ;   type_error(oneof([first, last]), Where)   ),
    (   compound(Directory)
    ->  absolute_file_name(Directory, Path, [file_type(directory), access(exist)])
    ;   absolute_file_name(Directory, Path)   ),
    prolog_to_os_filename(Path, Place),
    ready(sys, _), run(sys:path, Places, [], py_call/2),
    (   memberchk(Place, Places) -> true
    ;   Where == first -> run(sys:path:insert(0, Place), _, [], py_call/2)
    ;   run(sys:path:append(Place), _, [], py_call/2)   ).

/* Terms as Python prints the objects they stand for. */
py_pp(Term) :- py_pp(Term, []).
py_pp(Term, Options) :- current_output(Out), py_pp(Out, Term, Options).
py_pp(Out, Term, Options) :-
    must_be(list, Options),
    named_options(Options, Named),
    (   memberchk(nl=Line, Named) -> true ; Line = true   ),
    keywords(Named, Keywords),
    (   Line == true, \+ memberchk(sort_dicts=_, Keywords)
    ->  Keywords1 = [sort_dicts= @(false)|Keywords]
    ;   Keywords1 = Keywords   ),
    compound_name_arguments(Call, pformat, [Term|Keywords1]),
    called(pprint:Call, Text, [py_string_as(string)], py_call/3),
    (   Line == true -> format(Out, '~s~n', [Text]) ; write(Out, Text)   ).
named_options([], []).
named_options([Option|Options], [Name=Value|Named]) :-
    (   compound(Option), ( Option = (Name=Value) ; compound_name_arguments(Option, Name, [Value]) )
    ->  true
    ;   domain_error(option, Option)   ),
    named_options(Options, Named).
keywords([], []).
keywords([Name=Value|Named], Keywords) :-
    (   Name == nl -> Keywords = Keywords1 ; Keywords = [Name=Value|Keywords1]   ),
    keywords(Named, Keywords1).

py_version :-
    ready(sys, _), run(sys:version, Version, [py_string_as(string)], py_call/2),
    split_string(Version, "\n", " ", Lines), atomic_list_concat(Lines, ' ', Text),
    print_message(information, python(version(Text))),
    forall(environment(Directory), print_message(information, python(environment(Directory)))).

prolog:message(python(version(Text))) --> [ 'Python ~w'-[Text] ].
prolog:message(python(environment(Directory))) -->
    [ 'Packages are those of the virtual environment ~q'-[Directory] ].
prolog:message(python(no_packages(Directory, Packages))) -->
    [ 'The virtual environment ~q has no directory ~q for its packages'-[Directory, Packages] ].

prolog:error_message(python_error(Class, Object)) -->
    { py_is_object(Object), run(str(Object), Text, [py_string_as(string)], py_call/2),
      split_string(Text, "\n", "", Lines) },
    [ 'Python ', ansi(code, '~q', [Class]), ':' ],
    said(Lines).
prolog:error_message(permission_error(import_as, py_module, Name)) -->
    [ 'No permission to import a module as ~q: there is one of that name'-[Name] ].
said([]) --> [].
said([Line|Lines]) --> [ nl, '  ~s'-[Line] ], said(Lines).

prolog:message_context(context(_, python_stack(Stack))) -->
    { current_prolog_flag(py_backtrace, true), py_is_object(Stack),
      current_prolog_flag(py_backtrace_depth, Depth),
      run(traceback:format_tb(Stack, Depth), Entries, [py_string_as(string)], py_call/2) },
    [ nl, 'Python stack:', nl ],
    entries(Entries).
entries([]) --> [].
entries([Entry|Entries]) -->
    { split_string(Entry, "\n", "", Lines) },
    entry(Lines), entries(Entries).
entry([]) --> [].
entry([Line]) --> !, [ '~s'-[Line] ].
entry([Line|Lines]) --> [ '~s'-[Line], nl ], entry(Lines).

/* As a directive of its own py_add_lib_dir/1,2 means a directory beside the file, which must
   be there. */
beside(Directory, Where, (:- janus:py_add_lib_dir(Path, Where))) :-
    prolog_load_context(module, Module),
    predicate_property(Module:py_add_lib_dir(_, _), imported_from(janus)),
    must_be(nonvar, Directory),
    (   \+ compound(Directory), is_absolute_file_name(Directory) -> Path = Directory
    ;   prolog_load_context(directory, Here),
        absolute_file_name(Directory, Path,
                           [relative_to(Here), file_type(directory), access(exist)])   ).
:- multifile system:term_expansion/2.
:- dynamic system:term_expansion/2.
system:term_expansion((:- py_add_lib_dir(Directory)), Goal) :-
    janus:beside(Directory, last, Goal).
system:term_expansion((:- py_add_lib_dir(Directory, Where)), Goal) :-
    janus:beside(Directory, Where, Goal).
