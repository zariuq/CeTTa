/* Which library has a predicate, and the indexes that directories of libraries
 * have for that. */
:- module(system_libraries, [
    require/1, autoload_call/1, autoload_path/1, reload_library_index/0,
    make_library_index/1, make_library_index/2, '$update_library_index'/1, gc_file_search_cache/1,
    '$load_declared'/0
]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(pairs)).
:- meta_predicate require(:), autoload_call(0).
:- multifile prolog:message//1.
prolog:message(make(library_index(Directory))) --> [ 'Updating index for library ~w'-[Directory] ].

/* require(:Indicators): the predicates mean what they do in the libraries. */
require(Spec) :-
    strip_module(Spec, Module, Indicators),
    indicators(Indicators, List),
    maplist(required(Module), List).

indicators(Spec, _) :- var(Spec), !, instantiation_error(Spec).
indicators(Spec, List) :- is_list(Spec), !, maplist(indicator, Spec, List).
indicators((A, B), List) :- !, indicators(A, As), indicators(B, Bs), append(As, Bs, List).
indicators(Spec, [Indicator]) :- indicator(Spec, Indicator).

indicator(Spec, _) :- var(Spec), !, instantiation_error(Spec).
indicator(_:Spec, Indicator) :- !, indicator(Spec, Indicator).
indicator(Name//Arity0, Name/Arity) :- !, must_be(integer, Arity0), Arity is Arity0+2, named(Name, Arity).
indicator(Name/Arity, Name/Arity) :- !, named(Name, Arity).
indicator(Spec, _) :- type_error(predicate_indicator, Spec).

/* This is for the errors of what cannot name a predicate. */
named(Name, Arity) :- compound_name_arity(_, Name, Arity).

required(Module, Name/Arity) :-
    functor(Head, Name, Arity),
    (   predicate_property(system:Head, built_in) -> true
    ;   '$in_library'(Name, Arity, File)
    ->  (   predicate_property(Module:Head, imported_from(Home)), module_property(Home, file(Path)),
            file_name_extension(File, _, Path)
        ->  true
        ;   current_prolog_flag(autoload, false) -> use_module(Module:File, [Name/Arity])
        ;   module_property(_, file(Path)), file_name_extension(File, _, Path)
        ->  use_module(Module:File, [Name/Arity])
        ;   autoload(Module:File, [Name/Arity])
        )
    ;   print_message(error, error(existence_error(procedure, Name/Arity), _))
    ).

/* A goal whose predicate is neither there nor in a library fails. */
autoload_call(Goal0) :-
    strip_module(Goal0, Module0, Goal),
    (   nonvar(Goal), Goal = Module:Goal1, var(Module)
    ->  callable_goal(Goal1), current_predicate(_, Module:Goal1), !, call(Module:Goal1)
    ;   callable_goal(Goal), predicate_property(Module0:Goal, visible), call(Module0:Goal)
    ).

callable_goal(Goal) :-
    (   var(Goal) -> instantiation_error(Goal)
    ;   callable(Goal), Goal \== [] -> true
    ;   type_error(callable, Goal)
    ).

/* The files that autoload/1,2 has named load now and not when they are needed. */
'$load_declared' :-
    '$declared_files'(Files),
    forall(member(declared(Module, Written, File, Imports, Place), Files),
           ignore(load_declared(Module:File, Imports, Written, Place))),
    length(Files, Count),
    print_message(informational, autoload(disabled(Count))).

load_declared(File, Imports, Written, Place) :-
    catch(use_module(File, Imports), Error, true),
    (   var(Error) -> true
    ;   Error = error(existence_error(source_sink, _), _)
    ->  print_message(warning, error(autoload(no_file(Written)), autoload(Place)))
    ;   print_message(error, Error)
    ).

/* Predicates are looked for in the libraries of a directory once it is one of
 * the places of autoload. */
autoload_path(Directory) :-
    (   user:file_search_path(autoload, Directory) -> true
    ;   assertz(user:file_search_path(autoload, Directory))
    ),
    reload_library_index.

/* Packs come with places of their own, which this finds. */
reload_library_index :-
    ( '$pack_library'(_) -> true ; true ),
    '$forget_index',
    forall(( user:file_search_path(autoload, Place),
             absolute_file_name(Place, Directory,
                                [file_type(directory), access(read), file_errors(fail), solutions(all)]),
             directory_file_path(Directory, 'INDEX.pl', Index), access_file(Index, read)
           ),
           read_index(Directory, Index)).

read_index(Directory, Index) :-
    setup_call_cleanup(open(Index, read, In), entries(In, Directory, Entries), close(In)),
    keysort(Entries, Sorted), group_pairs_by_key(Sorted, Groups),
    forall(member(File-Named, Groups),
           ( pairs_keys_values(Named, [Module|_], Exports), directory_file_path(Directory, File, Path),
             '$index_library'(Path, Module, Exports) )).

entries(In, Directory, Entries) :-
    read(In, Term),
    (   Term == end_of_file -> Entries = []
    ;   ( Term = index(Head, Module, File) -> true ; Term = index(Name, Arity, Module, File), functor(Head, Name, Arity) )
    ->  (   Head = op:Operator -> Export = Operator
        ;   functor(Head, Name1, Arity1), Export = Name1/Arity1
        ),
        Entries = [File-(Module-Export)|Rest],
        entries(In, Directory, Rest)
    ;   print_message(error, format("Illegal term in INDEX file of directory ~w: ~p", [Directory, Term])),
        entries(In, Directory, Entries)
    ).

/* make_library_index(+Directory, +Patterns): INDEX.pl says for each predicate
 * that a file of the directory exports, in which file and module it is. It is
 * written if a file, or the directory, is newer. A directory can have a script
 * MKINDEX.pl that does it. */
make_library_index(Directory) :-
    (   index_directory(Directory, Path)
    ->  directory_file_path(Path, 'MKINDEX.pl', Script),
        (   access_file(Script, read) -> load_files(user:Script, [silent(true)])
        ;   findall(Pattern, ( library_extension(Extension), atom_concat('*.', Extension, Pattern) ), Patterns),
            update_index(Path, Patterns)
        )
    ;   true
    ).
make_library_index(Directory, Patterns) :-
    (   var(Patterns) -> true
    ;   index_directory(Directory, Path) -> update_index(Path, Patterns)
    ;   true
    ).

index_directory(Directory, Path) :-
    absolute_file_name(Directory, Path, [file_type(directory), access(write), file_errors(fail)]).

library_extension(Extension) :- user:prolog_file_type(Extension, prolog), Extension \== qlf.

update_index(Directory, Patterns) :-
    is_list(Patterns),
    atom_concat(Directory, /, Prefix),
    foldl(matching(Prefix), Patterns, Files, []),
    atom_concat(Prefix, 'INDEX.pl', Index),
    (   \+ outdated(Index, Directory, Files) -> true
    ;   print_message(informational, make(library_index(Prefix))),
        foldl(exports(Prefix), Files, Entries, []),
        setup_call_cleanup(open(Index, write, Out),
                           ( format(Out, "/* Which file has a predicate. Made by make_library_index/1,2. */~n~n", []),
                             forall(member(index(Head, Module, File), Entries),
                                    format(Out, "index(~k, ~k, ~k).~n", [Head, Module, File])) ),
                           close(Out))
    ).

/* '$update_library_index'(+Options), what make/0 does for the libraries: the
 * indexes that the places of autoload have are brought up to date. user(false)
 * leaves the directories of the user alone; no other has an index here. */
'$update_library_index'(Options) :-
    (   '$option'(user(false), Options) -> true
    ;   findall(Directory, ( user:file_search_path(autoload, Place),
                             absolute_file_name(Place, Directory,
                                                [ file_type(directory), access(write), file_errors(fail),
                                                  solutions(all) ]) ), Directories0),
        sort(Directories0, Directories),
        findall(Directory, ( member(Directory, Directories), brought_up_to_date(Directory) ), Changed),
        ( Changed == [] -> true ; reload_library_index )
    ).

brought_up_to_date(Directory) :-
    directory_file_path(Directory, 'INDEX.pl', Index),
    access_file(Index, write), exists_file(Index), time_file(Index, Before),
    make_library_index(Directory),
    time_file(Index, After), After =\= Before.

matching(Prefix, Pattern, Files, Rest) :-
    atom_concat(Prefix, Pattern, Path), expand_file_name(Path, Found), append(Found, Rest, Files).

outdated(Index, _, _) :- \+ exists_file(Index), !.
outdated(Index, Directory, Files) :-
    time_file(Index, Made),
    newer([Directory|Files], Made).
newer([File|Files], Made) :-
    time_file(File, Time),
    (   Time > Made -> true ; newer(Files, Made)   ).

exports(Prefix, File, Entries, Rest) :-
    (   \+ access_file(File, read)
    ->  print_message(warning, error(existence_error(source_sink, File), _)), Entries = Rest
    ;   \+ exists_directory(File),
        setup_call_cleanup(open(File, read, In), header(In, Module, Exports), close(In))
    ->  file_name_extension(Stem, _, File), atom_concat(Prefix, Name, Stem),
        foldl(entry(Module, Name), Exports, Entries, Rest)
    ;   Entries = Rest
    ).

/* A file that does not begin as a module has nothing for an index. */
header(In, Module, Exports) :-
    (   peek_char(In, #) -> skip(In, 0'\n) ; true   ),
    catch(read(In, Term), error(syntax_error(_), _), fail),
    (   Term = (:- encoding(Encoding)), atom(Encoding) -> set_stream(In, encoding(Encoding)), header(In, Module, Exports)
    ;   Term = (:- module(Module, Exports)), atomic(Module), is_list(Exports)
    ).

entry(Module, File, Export, Entries, Rest) :-
    (   exported(Export, Head) -> Entries = [index(Head, Module, File)|Rest] ; Entries = Rest   ).

exported(Export, _) :- var(Export), !, fail.
exported(op(P, T, N), op:op(P, T, N)) :- !, ground(P/T/N).
exported(_:_, _) :- !, fail.
exported(Name//Arity0, Head) :- !, nonvar(Name), nonvar(Arity0), Arity is Arity0+2, exported(Name/Arity, Head).
exported(Name/Arity, Head) :- !,
    nonvar(Name), nonvar(Arity),
    compound_name_arity(Head0, Name, Arity),
    (   Arity =:= 0 -> Head = Name
    ;   Head0 =.. [_|Marks], maplist(=(?), Marks), Head = Head0
    ).
exported(Export, _) :- type_error(predicate_indicator, Export).

/* gc_file_search_cache(+Level): nothing that is found is kept, so that there is
 * nothing to forget. */
gc_file_search_cache(Level) :- catch(_ is Level, error(Formal, _), refuse(Formal)).
refuse(Formal) :- throw(error(Formal, context(system:gc_file_search_cache/1, _))).
