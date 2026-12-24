:- module(system_files, [
    working_directory/2, chdir/1,
    absolute_file_name/2, absolute_file_name/3, expand_file_search_path/2,
    exists_source/1, exists_source/2,
    tmp_file_stream/3, shell/0, shell/1, shell/2,
    expand_file_name/2, prolog_to_os_filename/2
]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).

/* The name of the working directory ends in a slash. */
working_directory(Old, New) :-
    '$host_service'(absolute_path('', '', Now)),
    ( Old == New -> Old = Now ; Old = Now, chdir(New) ).
chdir(Directory) :- '$host_service'(change_directory(Directory)).

/* absolute_file_name(+File, -Path, +Options): the first file that File can
 * stand for and that Options allow, or each of them. */
absolute_file_name(File, Path) :-
    absolute_file_name(File, Path, [relative_to('.'), file_errors(fail)]).
absolute_file_name(File, Options, Path) :-
    is_list(Options), \+ is_list(Path), !,
    absolute_file_name(File, Path, Options).
absolute_file_name(File, Path, Options) :-
    ( is_list(Options) -> true ; domain_error(options, Options) ),
    options_have_values(Options),
    option(access(Access), Options, none), access(Access),
    choice(file_errors, [error, fail], Options, Errors),
    choice(solutions, [first, all], Options, Solutions),
    choice(expand, [false, true], Options, Expand),
    ( option(file_type(Type), Options) -> true ; Type = txt ),
    ( option(extensions(Extensions), Options) -> must_be(list, Extensions), atoms(Extensions)
    ; type_extensions(Type, Extensions) ),
    directory_of(Options, Directory),
    ( Solutions == all -> file(File, Expand, Directory, Extensions, Type, Access, Path)
    ; file(File, Expand, Directory, Extensions, Type, Access, Path) -> true
    ; Errors == error, existence_error(source_sink, File) ).

options_have_values([]).
options_have_values([Option|Options]) :-
    must_be(compound, Option),
    ( compound_name_arity(Option, _, 1) -> true ; Option = (_ = _) -> true
    ; domain_error(option, Option) ),
    options_have_values(Options).

access(Access) :- var(Access), !, Access = none.
access(Access) :- must_be(atom, Access),
    ( memberchk(Access, [none, read, write, append, execute, exist]) -> true
    ; domain_error(io_mode, Access) ).

/* The first of the values is the default. */
choice(Name, Values, Options, Value) :-
    Values = [Default|_], Option =.. [Name, Value], option(Option, Options, Default),
    ( var(Value) -> instantiation_error(Value) ; memberchk(Value, Values) -> true
    ; Name == expand -> type_error(boolean, Value) ; domain_error(Name, Value) ).

type_extensions(Type, _) :- var(Type), !, instantiation_error(Type).
type_extensions(Type, ['']) :- memberchk(Type, [txt, regular, directory]), !.
type_extensions(Type, Extensions) :-
    findall(Extension, extension_of(Type, Extension), Found), Found \== [], !,
    append(Found, [''], Extensions).
type_extensions(Type, _) :- domain_error(file_type, Type).

extension_of(source, Extension) :- !, extension_of(prolog, Extension).
extension_of(Type, Extension) :- of_user(prolog_file_type(Extension, Type)).
extension_of(prolog, pl).
extension_of(prolog, prolog).
extension_of(executable, so).

atoms([]).
atoms([Atom|Atoms]) :- must_be(atom, Atom), atoms(Atoms).

/* What a relative path starts from: a directory or that of a file, in a
 * directive that of the file being loaded, or else the working directory. */
directory_of(Options, Directory) :-
    option(relative_to(File), Options), !,
    '$text'(File, 2, string, Text),
    ( exists_directory(Text) -> Directory = Text ; file_directory_name(Text, Directory) ).
directory_of(_, Directory) :- prolog_load_context(directory, Directory), !.
directory_of(_, '').

file(File, Expand, Directory, Extensions, Type, Access, Path) :-
    expand_file_search_path(File, Name0),
    ( Expand == true -> expand_file_name(Name0, Names), member(Name, Names) ; Name = Name0 ),
    '$host_service'(absolute_path(Directory, Name, Stem)),
    member(Extension, Extensions),
    ( Extension == '' -> Path = Stem
    ; file_name_extension(_, Extension, Stem) -> Path = Stem
    ; file_name_extension(Stem, Extension, Path) ),
    ( Type == directory -> exists_directory(Path), access_file(Path, Access)
    ; Access == none -> true
    ; \+ exists_directory(Path), access_file(Path, Access) ).

/* Every name that a file can have: Alias(Path) stands for Path in each
 * directory that the alias has. */
expand_file_search_path(File, _) :- var(File), !, instantiation_error(File).
expand_file_search_path(File, Name) :-
    compound(File), File \= _/_, \+ is_list(File), !,
    File =.. [Alias, Path],
    path_text(Path, Text),
    search_directory(Alias, Directory),
    ( Text == '' -> Name = Directory ; directory_file_path(Directory, Text, Name) ).
expand_file_search_path(File, Name) :- is_list(File), File \== [], !, Name = _, fail.
expand_file_search_path(File, _) :- number(File), !, type_error(string, File).
expand_file_search_path(File, Name) :- path_text(File, Name).

path_text(Path, _) :- var(Path), !, instantiation_error(Path).
path_text(Front/Back, Path) :- !,
    path_text(Front, Left), path_text(Back, Right),
    atomic_list_concat([Left, Right], /, Path).
path_text([], '') :- !.
path_text(Path, Text) :- atomic(Path), '$text'(Path, 1, string, String), atom_string(Text, String).

search_directory(Alias, Directory) :-
    ( of_user(file_search_path(Alias, Path)) ; search_path(Alias, Path) ),
    ( compound(Path), Path \= _/_ -> expand_file_search_path(Path, Directory)
    ; path_text(Path, Directory) ).

search_path(library, Directory) :- of_user(library_directory(Directory)).
search_path(library, Directory) :- '$host_service'(library_directory(Directory)).
search_path(path, Directory) :-
    getenv('PATH', Path), atomic_list_concat(Directories, :, Path), member(Directory, Directories).

/* What a program adds in module user. */
of_user(Goal) :-
    predicate_property(user:Goal, defined), \+ predicate_property(user:Goal, imported_from(_)),
    user:Goal.

exists_source(Source) :- exists_source(Source, _).
exists_source(Source, Path) :-
    absolute_file_name(Source, Path, [file_type(prolog), access(read), file_errors(fail)]).

/* tmp_file_stream(-File, -Stream, +Options) or (+Encoding, -File, -Stream). */
tmp_file_stream(File, Stream, Options) :-
    var(File), !,
    must_be(list, Options),
    option(encoding(Encoding), Options, utf8), option(extension(Extension), Options, ''),
    temporary_stream(Encoding, Extension, File, Stream).
tmp_file_stream(Encoding, File, Stream) :- temporary_stream(Encoding, '', File, Stream).

temporary_stream(Encoding, Extension, File, Stream) :-
    must_be(atom, Encoding),
    ( Encoding == binary -> How = type(binary) ; How = encoding(Encoding) ),
    '$host_service'(temporary_file(Extension, Name)),
    open(Name, write, Opened, [How]),
    File = Name, Stream = Opened.

/* Commands run by the system's shell. */
shell :- ( getenv('SHELL', Shell) -> true ; Shell = '/bin/sh' ), shell(Shell).
shell(Command) :- shell(Command, 0).
shell(Command, Status) :-
    '$text'(Command, 3, string, Text),
    '$host_service'(process_create(path(sh), ['-c', Text], [process(Process)])),
    '$host_service'(process_wait(Process, How)),
    ( How = exit(Code) -> Status = Code
    ; How = killed(Signal), throw(error(shell(signal(Signal), Command), context(shell/2, _))) ).

prolog_to_os_filename(Name, Name).

/* A leading ~ or ~User and each $Variable are replaced first. The parts of
 * the path with wildcards then name the files that they match. */
expand_file_name(Pattern, Files) :-
    '$text'(Pattern, 3, string, Text),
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
    ; Name \== '', '$host_service'(home_directory(Name, Home)) -> true
    ; existence_error(user, Name) ),
    atom_codes(Home, Front), append(Front, Tail, Path).
home(Codes, Codes).

variables([], []).
variables([0'$|Codes], Path) :-
    variable_name(Codes, Name, Rest), Name \== [], !,
    atom_codes(Variable, Name),
    ( getenv(Variable, Value) -> true ; existence_error(variable, Variable) ),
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
      catch(directory_files(Directory, Names), error(_, _), fail),
      member(Name, Names),
      ( sub_atom(Name, 0, 1, _, '.') -> sub_string(Pattern, 0, 1, _, ".") ; true ),
      wildcard_match(Pattern, Name) ),
    string_concat(Prefix, Name, Path),
    matching(Parts, next, Path, File).
