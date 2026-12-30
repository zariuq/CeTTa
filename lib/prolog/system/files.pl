:- module(system_files, [
    working_directory/2, chdir/1,
    absolute_file_name/2, absolute_file_name/3, expand_file_search_path/2, '$search_path'/2,
    '$find_source'/2,
    exists_source/1, exists_source/2,
    tmp_file_stream/3, shell/0, shell/1, shell/2,
    expand_file_name/2, prolog_to_os_filename/2
]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).

/* The name of the working directory ends in a slash. */
working_directory(Old, New) :-
    '$absolute_path'('', '', Now),
    ( Old == New -> Old = Now ; Old = Now, chdir(New) ).
chdir(Directory) :- '$chdir'(Directory).

/* absolute_file_name(+File, -Path): the first of the places that an alias has for
 * File where there is a file or a directory, or else the first of them all. */
absolute_file_name(File, Path) :-
    complete(File),
    (   atomic(File)
    ->  ( is_absolute_file_name(File) -> true ; true ),
        '$absolute_path'('', File, Whole), Path = Whole
    ;   absolute_file_name(File, Place, [solutions(all)]),
        ( exists_file(Place) ; exists_directory(Place) )
    ->  Path = Place
    ;   absolute_file_name(File, Path, [file_errors(fail)])
    ).

/* absolute_file_name(+File, -Path, +Options): the first file that File can
 * stand for and that Options allow, or each of them. */
absolute_file_name(File, Options, Path) :-
    is_list(Options), \+ is_list(Path), !,
    absolute_file_name(File, Path, Options).
absolute_file_name(File, Path, Options0) :-
    ( is_list(Options0) -> Options = Options0
    ; is_dict(Options0) -> '$options'(Options0, Options)
    ; domain_error(options, Options0)
    ),
    options_have_values(Options),
    complete(File),
    option(access(Access), Options, none), access(Access),
    choice(file_errors, [error, fail], Options, Errors),
    choice(solutions, [first, all], Options, Solutions),
    ( option(file_type(Type), Options) -> must_be(atom, Type) ; Type = [] ),
    ( option(extensions(Extensions), Options) -> must_be(list, Extensions), atoms(Extensions)
    ; type_extensions(Type, Extensions) ),
    ( atomic(File), option(expand(Expand), Options) -> must_be(boolean, Expand), expand_file_name(File, Files)
    ; File == [] -> Files = ['']
    ; Files = [File] ),
    Wanted = wanted(Extensions, Type, Access),
    member(One, Files),
    ( Solutions == all -> file(One, Wanted, Options, Path)
    ; file(One, Wanted, Options, Path) -> true
    ; Errors == error, existence_error(source_sink, File) ),
    ( Solutions == all -> true ; ! ).

/* A term with a variable is no file, but it can be one that is not known yet. */
complete(File) :- ( compound(File), \+ ground(File) -> instantiation_error(File) ; true ).

options_have_values([]).
options_have_values([Option|Options]) :-
    must_be(compound, Option),
    ( compound_name_arity(Option, _, 1) -> true ; Option = (_ = _) -> true
    ; domain_error(option, Option) ),
    options_have_values(Options).

access(Access) :- var(Access), !, Access = none.
access(Access) :- must_be(atom, Access),
    ( memberchk(Access, [none, read, write, append, execute, search, exist]) -> true
    ; domain_error(io_mode, Access) ).

/* The first of the values is the default. */
choice(Name, Values, Options, Value) :-
    Values = [Default|_], Option =.. [Name, Value], option(Option, Options, Default),
    ( var(Value) -> instantiation_error(Value) ; memberchk(Value, Values) -> true
    ; domain_error(Name, Value) ).

type_extensions(Type, _) :- var(Type), !, instantiation_error(Type).
type_extensions(Type, ['']) :- memberchk(Type, [[], txt, regular, directory]), !.
type_extensions(Type, Extensions) :-
    findall(Extension, extension_of(Type, Extension), Found), Found \== [], !,
    append(Found, [''], Extensions).
type_extensions(Type, _) :- domain_error(file_type, Type).

extension_of(Type, Extension) :- user:prolog_file_type(Extension, Type).

atoms([]).
atoms([Atom|Atoms]) :- must_be(atom, Atom), atoms(Atoms).

/* file(+File, +Wanted, +Options, -Path): what an alias stands for starts from the
 * working directory, any other relative name from the directory that the options
 * give or else, in a directive, from that of the file being loaded. If it is not
 * there it may still be in the working directory. */
file(File, Wanted, Options, Path) :-
    compound(File), File \= _/_, \+ is_list(File), !,
    ( option(relative_to(Place), Options) -> directory_of(Place, _) ; true ),
    expand_file_search_path(File, Name),
    ( current_prolog_flag(verbose_file_search, true), \+ option(solutions(all), Options) ->
        told(File, Name, Wanted, Path)
    ; allowed(Name, Wanted, Path) ).
file(File, Wanted, Options, Path) :-
    expand_file_search_path(File, Name),
    ( is_absolute_file_name(Name) -> allowed(Name, Wanted, Path)
    ; option(relative_to(Place), Options) -> directory_of(Place, Directory),
        in_directory(Directory, Name, Wanted, Path)
    ; prolog_load_context(directory, Directory) ->
        ( in_directory(Directory, Name, Wanted, Path) *-> true
        ; \+ current_prolog_flag(source_search_working_directory, false),
          allowed(Name, Wanted, Path), found_elsewhere(Name, Path) )
    ; allowed(Name, Wanted, Path) ).

/* A place that does not exist is a directory if a slash ends its name. */
directory_of(Place, Directory) :-
    ( exists_directory(Place) -> Directory = Place
    ; atom_concat(Directory, /, Place) -> true
    ; file_directory_name(Place, Directory) ).

in_directory(Directory, Name, Wanted, Path) :-
    atomic_list_concat([Directory, /, Name], File), allowed(File, Wanted, Path).

/* What the options allow of a name and the extensions it can have. */
allowed(Name, wanted(Extensions, Type, Access), Path) :-
    extended(Extensions, Name, [], File), fits(Type, Access, File),
    '$absolute_path'('', File, Path).

/* Each name once, although it can have one of the extensions already. */
extended([Extension|Extensions], Name, Seen, File) :-
    ( ( Extension == '' ; file_name_extension(_, Extension, Name) ) -> Next = Name
    ; file_name_extension(Name, Extension, Next) ),
    ( memberchk(Next, Seen) -> extended(Extensions, Name, Seen, File)
    ; Extensions == [] -> File = Next
    ; File = Next
    ; extended(Extensions, Name, [Next|Seen], File) ).

% For a registered scheme these are observable calls. Test access first.
fits(directory, Access, File) :- !, access_file(File, Access), exists_directory(File).
fits([], none, _) :- !.
fits(_, Access, File) :- access_file(File, Access), \+ exists_directory(File).

/* With the flag verbose_file_search each place where a file could be is told. */
told(File, Name, wanted(Extensions, Type, Access), Path) :-
    ( Type \== [] -> Pairs = [file_type-Type] ; Access == none -> Pairs = [] ; Pairs = [file_type-regular] ),
    ( Access == none -> dict_pairs(Conditions, _, Pairs) ; dict_pairs(Conditions, _, [access-Access|Pairs]) ),
    extended(Extensions, Name, [], Place),
    '$absolute_path'('', Place, Path),
    ( fits(Type, Access, Place) -> print_message(informational, file_search(found(File, Conditions), Path))
    ; print_message(informational, file_search(tried(File, Conditions), Path)), fail ).

/* That a file was found only in the working directory is told once for each name. */
:- dynamic elsewhere/1.
found_elsewhere(Name, _) :- elsewhere(Name), !.
found_elsewhere(Name, Path) :-
    assertz(elsewhere(Name)),
    print_message(warning, deprecated(source_search_working_directory(Name, Path))).

:- multifile prolog:message//1.
prolog:message(deprecated(source_search_working_directory(Name, _))) -->
    [ 'Found file ', ansi(code, '~w', [Name]), ' relative to the current working directory.', nl,
      'This behaviour is deprecated but still supported by', nl, 'the Prolog flag ',
      ansi(code, source_search_working_directory, []), '.' ].
prolog:message(file_search(What, Path)) --> file_search(What, Path).

file_search(found(File, Conditions), Path) --> [ 'File search: ~p --> ~p OK ~p'-[File, Path, Conditions] ].
file_search(tried(File, Conditions), Path) --> [ 'File search: ~p --> ~p NO ~p'-[File, Path, Conditions] ].

/* Every name that a file can have: Alias(Path) stands for Path in each
 * directory that the alias has, of which some are named by an alias again. */
expand_file_search_path(File, Name) :- expanded(File, File, [], Name).

expanded(File, _, _, _) :- var(File), !, instantiation_error(File).
expanded(File, Whole, Used, Name) :-
    compound(File), File \= _/_, \+ is_list(File), !,
    File =.. [Alias, Path],
    path_text(Path, Text),
    user:file_search_path(Alias, Place),
    (   compound(Place), Place \= _/_
    ->  (   length(Used, 16) -> throw(error(loop_error(Whole), file_search(Used)))
        ;   expanded(Place, Whole, [Alias=Place|Used], Directory)
        )
    ;   path_text(Place, Directory)
    ),
    (   Text == '.' -> Name = Directory
    ;   sub_atom(Directory, _, 1, 0, /) -> atom_concat(Directory, Text, Name)
    ;   atomic_list_concat([Directory, Text], /, Name)
    ).
expanded(File, _, _, _) :- is_list(File), File \== [], !, fail.
expanded(File, _, _, Name) :- atomic(File), File \== [], !, Name = File.
expanded(File, _, _, Name) :- path_text(File, Name).

path_text(Path, _) :- var(Path), !, instantiation_error(Path).
path_text(Front/Back, Path) :- !,
    path_text(Front, Left), path_text(Back, Right),
    atomic_list_concat([Left, Right], /, Path).
path_text([], _) :- !, type_error(text, []).
path_text(Path, Text) :- atomic(Path), '$text'(Path, 1, string, String), atom_string(Text, String).

/* The places that user:file_search_path/2 has from the environment. What
 * belongs to the user, or to all users, is where the reference system looks for
 * it, so that a program finds its files under both. */
'$search_path'(path, Place) :- getenv('PATH', Path), in_path(Path, Place).
'$search_path'(pack, Place) :-
    (   getenv('SWIPL_PACK_PATH', Path) -> in_path(Path, Place) ; Place = app_data(pack)   ).
'$search_path'(user_app_data, Place) :- of_program('XDG_DATA_HOME', '~/.local/share', Place).
'$search_path'(common_app_data, Place) :- of_program('XDG_DATA_DIRS', '/usr/local/share:/usr/share', Place).
'$search_path'(user_app_config, Place) :- of_program('XDG_CONFIG_HOME', '~/.config', Place).
'$search_path'(common_app_config, Place) :- of_program('XDG_CONFIG_DIRS', '/etc/xdg', Place).

in_path(Path, Directory) :- atomic_list_concat(Directories, :, Path), member(Directory, Directories).

/* Directories for the data of programs are named by the environment, and by
 * custom if it does not name them. */
of_program(Variable, Custom, Place) :-
    (   getenv(Variable, Path), Path \== '' -> true ; expand_file_name(Custom, [Path])   ),
    in_path(Path, Directory),
    atom_concat(Directory, '/swi-prolog', Place), exists_directory(Place).

/* The loader asks where the file is that Source names. */
'$find_source'(Load, Source) :- exists_source(Source, Path), '$load_from'(Load, Path).

exists_source(Source) :- exists_source(Source, _).
exists_source(Source, Path) :-
    absolute_file_name(Source, Path, [file_type(prolog), access(read), file_errors(fail)]).

/* tmp_file_stream(-File, -Stream, +Options) or (+Encoding, -File, -Stream). */
tmp_file_stream(File, Stream, Options0) :-
    var(File), !,
    '$options'(Options0, Options),
    option(encoding(Encoding), Options, utf8), option(extension(Extension), Options, ''),
    temporary_stream(Encoding, Extension, File, Stream).
tmp_file_stream(Encoding, File, Stream) :- temporary_stream(Encoding, '', File, Stream).

temporary_stream(Encoding, Extension, File, Stream) :-
    must_be(atom, Encoding),
    ( Encoding == binary -> How = type(binary) ; How = encoding(Encoding) ),
    '$temporary_file'(Extension, Name),
    open(Name, write, Opened, [How]),
    File = Name, Stream = Opened.

/* text_for(+Predicate, +Term, -Text): what is wrong with the text is an error of the predicate. */
text_for(Predicate, Term, Text) :-
    catch('$text'(Term, 3, string, Text), error(Formal, _),
        throw(error(Formal, context(system:Predicate, _)))).

/* Commands run by the system's shell. */
shell :- ( getenv('SHELL', Shell) -> true ; Shell = '/bin/sh' ), shell(Shell).
shell(Command) :- shell(Command, 0).
shell(Command, Status) :-
    text_for(shell/2, Command, Text),
    '$process_create'('/bin/sh', ['-c', Text], [process(Process)]),
    '$process_wait'(Process, How, []),
    ( How = exit(Code) -> Status = Code
    ; How = killed(Signal), throw(error(shell(signal(Signal), Command), context(shell/2, _))) ).

prolog_to_os_filename(Name, Name).

/* A leading ~ or ~User and each $Variable are replaced first. The parts of
 * the path with wildcards then name the files that they match. */
expand_file_name(Pattern, Files) :-
    text_for(expand_file_name/2, Pattern, Text),
    string_codes(Text, Codes0),
    home(Codes0, Codes1), variables(Codes1, Codes),
    ( member(Wild, `*?[{\\`), memberchk(Wild, Codes) ->
        string_codes(Whole, Codes), split_string(Whole, "/", "", Parts),
        maplist_part(Parts, Checked),
        ( member(wild(_), Checked) -> findall(File, matching(Checked, first, "", File), Found), sort(Found, Names)
        ; plain(Checked, Names0), atomics_to_string(Names0, "/", Name), Names = [Name] )
    ; string_codes(Name, Codes), Names = [Name] ),
    atoms(Names, Files).

atoms([], []).
atoms([Text|Texts], [Atom|Atoms]) :- atom_string(Atom, Text), atoms(Texts, Atoms).

home([0'~|Codes], Path) :- !,
    ( append(User, [0'/|Rest], Codes) -> Tail = [0'/|Rest] ; User = Codes, Tail = [] ),
    atom_codes(Name, User),
    ( Name == '', getenv('HOME', Home) -> true
    ; Name \== '', '$home_directory'(Name, Home) -> true
    ; throw(error(existence_error(user, Name), context(system:expand_file_name/2, _))) ),
    atom_codes(Home, Front), append(Front, Tail, Path).
home(Codes, Codes).

variables([], []).
variables([0'$|Codes], Path) :-
    variable_name(Codes, Name, Rest), Name \== [], !,
    atom_codes(Variable, Name),
    ( getenv(Variable, Value) -> true
    ; throw(error(existence_error(variable, Variable), context(system:expand_file_name/2, _))) ),
    atom_codes(Value, Front), append(Front, Tail, Path), variables(Rest, Tail).
variables([Code|Codes], [Code|Path]) :- variables(Codes, Path).
variable_name([Code|Codes], [Code|Name], Rest) :- code_type(Code, csym), !, variable_name(Codes, Name, Rest).
variable_name(Rest, [], Rest).

/* Each part of the path is wild(Pattern) or name(Text). */
maplist_part([], []).
maplist_part([Part|Parts], [Checked|Rest]) :-
    string_codes(Part, Codes),
    ( member(Wild, `*?[{`), unquoted(Wild, Codes) ->
        ( wildcard_match(Part, "") -> true ; true ), Checked = wild(Part)
    ; unquote(Codes, Text), string_codes(Name, Text), Checked = name(Name) ),
    maplist_part(Parts, Rest).
unquoted(Wild, [Code|Codes]) :-
    ( Code =:= 0'\\, Codes = [_|Rest] -> unquoted(Wild, Rest)
    ; Code =:= Wild -> true
    ; unquoted(Wild, Codes) ).
unquote([], []).
unquote([0'\\, Code|Codes], [Code|Text]) :- !, unquote(Codes, Text).
unquote([Code|Codes], [Code|Text]) :- unquote(Codes, Text).

plain([], []).
plain([name(Name)|Parts], [Name|Names]) :- plain(Parts, Names).

/* Only parts after a wild one need to exist. */
matching([], _, Path, Path) :- ( exists_file(Path) -> true ; exists_directory(Path) ).
matching([Part|Parts], Place, Before, File) :-
    ( Place == first -> Prefix = "" ; string_concat(Before, "/", Prefix) ),
    ( Part = name(Name) -> true
    ; Part = wild(Pattern),
      ( Prefix == "" -> Directory = "." ; Directory = Prefix ),
      catch(directory_files(Directory, Names), error(Reason, Context),
            directory_error(Reason, Context)),
      member(Name, Names),
      ( sub_atom(Name, 0, 1, _, '.') -> sub_string(Pattern, 0, 1, _, ".") ; true ),
      wildcard_match(Pattern, Name) ),
    string_concat(Prefix, Name, Path),
    matching(Parts, next, Path, File).

/* A missing or unreadable directory contributes no matches. An incomplete
 * enumeration cannot justify returning an empty list. */
directory_error(existence_error(_, _), _) :- !, fail.
directory_error(permission_error(read, _, _), _) :- !, fail.
directory_error(representation_error(max_path_length), _) :- !,
    throw(error(representation_error(max_path_length), context(system:expand_file_name/2, _))).
directory_error(Reason, Context) :- throw(error(Reason, Context)).
