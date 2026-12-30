/* Programs that look at programs read them with these. What a source says
 * about its own syntax holds for what follows it there, and what was the case
 * before is so again when the source is closed. */
:- module(prolog_source, [
    prolog_open_source/2, prolog_close_source/1, prolog_read_source_term/4,
    read_source_term_at_location/3, prolog_file_directives/3, prolog_canonical_source/2,
    load_quasi_quotation_syntax/2, file_name_on_path/2, file_alias_path/2,
    path_segments_atom/2, directory_source_files/3, valid_term_position/2
]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(option)).
:- autoload(library(pairs)).
:- meta_predicate load_quasi_quotation_syntax(:, +).

/* What a program can add. A term may need a library that rewrites it, a
 * source may be no file, and there may be other ways to read a term. */
:- multifile requires_library/2, alternate_syntax/4, prolog:alternate_syntax/4,
             prolog:quasi_quotation_syntax/2, prolog:xref_source_identifier/2,
             prolog:xref_open_source/2, prolog:xref_close_source/2.

/* The sources that are open, the last one first, as opened(In, How, Before):
 * the module, the checks of style and the place that were there before. For
 * each of them prefix(In, Flag) has the flag var_prefix that it asks for, or [].
 * An operator that it defines is kept in was(In, Operator) as it was, and
 * was(In, []) stands before the first one. */
:- thread_local opened/3, prefix/2, was/2.

/* prolog_canonical_source(+Source, -Id): the one name of a source. */
prolog_canonical_source(Source, Id) :-
    (   var(Source) -> Id0 = Source
    ;   prolog:xref_source_identifier(Source, Id1) -> Id0 = Id1
    ;   ( Source == user ; is_stream(Source) ) -> Id0 = Source
    ;   absolute_file_name(Source, Id0, [file_type(prolog), access(read), file_errors(fail)])
    ),
    Id = Id0.

/* prolog_open_source(+Id, -In): Id is what a hook knows, a stream or the name
 * of a file. A first line that begins with # is for the system. */
prolog_open_source(Id, In) :-
    (   prolog:xref_open_source(Id, In0) -> How = hook(Id)
    ;   is_stream(Id) -> In0 = Id, How = given
    ;   open(Id, read, In0), How = own
    ),
    catch(( after_first_line(In0), state(Before), transaction(kept(In0, How, Before)) ), Error, true),
    (   nonvar(Error) -> closed(How, In0), throw(Error) ; true   ),
    In = In0.

after_first_line(In) :- ( peek_char(In, #) -> skip(In, 10) ; true ).

state(before(Module, Style, Place)) :-
    prolog_load_context(module, Module),
    '$style'(Style, Style),
    (   nb_current('$reading', Place) -> true ; Place = []   ).

kept(In, How, Before) :-
    asserta(opened(In, How, Before)), asserta(prefix(In, [])), asserta(was(In, [])).

/* If there is more to read, those who rewrite terms still get to know that
 * this is the end. */
prolog_close_source(In) :-
    (   nonvar(In), opened(In, _, _) -> true
    ;   nonvar(In), is_stream(In) -> fail
    ;   at_end_of_stream(In)            % the error for what is no stream
    ),
    catch(( at_end_of_stream(In) -> true ; ignore(expand_term(end_of_file, _)) ), Ball, true),
    retract(opened(In, How, before(Module, Style, Place))), !,
    ignore(retract(prefix(In, _))),
    operators_as_before(In),
    '$set_source_module'(_, Module),
    '$style'(_, Style),
    nb_setval('$reading', Place),
    closed(How, In),
    (   nonvar(Ball), ( Ball = unwind(_) ; Ball = error(existence_error(stream, _), _) )
    ->  throw(Ball)
    ;   true
    ).

closed(given, _).
closed(own, In) :- ( is_stream(In) -> close(In, [force(true)]) ; true ).
closed(hook(Id), In) :- ( prolog:xref_close_source(Id, In) -> true ; closed(own, In) ).

operators_as_before(In) :-
    retract(was(In, Operator)), !,
    (   Operator = op(Priority, Type, Name)
    ->  op(Priority, Type, Name), operators_as_before(In)
    ;   true
    ).

/* prolog_read_source_term(+In, -Term, -Expanded, +Options): the next term as
 * read_clause/3 gives it, and what expand_term/2 makes of it. */
prolog_read_source_term(In, Term, Expanded, Options0) :-
    (   is_list(Options0) -> Options = Options0 ; merge_options(Options0, [], Options)   ),
    next_term(In, Term0, Position, Places, Options),
    expansion(In, Term0, Position, Places, Expanded0),
    obey(Expanded0, In),
    Term = Term0, Expanded = Expanded0.

next_term(In, Term, Position, Places, Options) :-
    (   prefix(In, Prefix), Prefix \== [], \+ option(var_prefix(_), Options)
    ->  Options1 = [var_prefix(Prefix)|Options]
    ;   Options1 = Options
    ),
    asked(term_position(Position), Options1, Options2),
    asked(subterm_positions(Places), Options2, Options3),
    read_clause(In, Term, Options3).

asked(Option, Options, Options1) :-
    (   is_list(Options), option(Option, Options) -> Options1 = Options
    ;   Options1 = [Option|Options]
    ).

/* While a source is open, the last term read from it is what messages are
 * about. */
expansion(In, Term, Position, Places, Expanded) :-
    (   stream_property(In, file_name(File))
    ->  stream_position_data(line_count, Position, Line), Place = File:Line
    ;   Place = none
    ),
    (   opened(In, _, _)
    ->  nb_setval('$reading', Place), rewritten(Term, Places, Expanded)
    ;   ( nb_current('$reading', Before) -> true ; Before = [] ),
        b_setval('$reading', Place), rewritten(Term, Places, Expanded), b_setval('$reading', Before)
    ).

rewritten(Term, Places, Expanded) :-
    (   nonvar(Term), \+ \+ needs(Term) -> true ; true   ),
    expand_term(Term, Places, Expanded, _).

needs(Term) :-
    requires_library(Term, Library),
    prolog_load_context(module, Module),
    ensure_loaded(Module:Library).

/* A declaration that changes the syntax is obeyed, also as a part of a
 * conjunction. What is wrong with one is for the compiler to say. */
obey(Term, _) :- var(Term), !.
obey([Term|Terms], In) :- !, obey(Term, In), obey(Terms, In).
obey((:- module(Module, Exports)), In) :-
    atom(Module), is_list(Exports), !,
    '$set_source_module'(_, Module),
    forall(( member(Export, Exports), nonvar(Export), Export = op(_, _, _) ),
           obeyed(Export, Module, In)).
obey((:- Directive), In) :- !, prolog_load_context(module, Module), obeyed(Directive, Module, In).
obey((?- Directive), In) :- !, prolog_load_context(module, Module), obeyed(Directive, Module, In).
obey(_, _).

obeyed(Directive, Module, In) :-
    catch(ignore(declared(Directive, Module, In)), Ball, true),
    (   nonvar(Ball), Ball = unwind(_) -> throw(Ball) ; true   ).

declared(Directive, _, _) :- var(Directive), !.
declared(Module:Directive, _, In) :- !, atom(Module), declared(Directive, Module, In).
declared((A, B), Module, In) :- obeyed(A, Module, In), obeyed(B, Module, In).
declared(op(Priority, Type, Names), Module, In) :- operators(Names, Priority, Type, Module, In).
declared(use_module(File), Module, In) :- imported(File, all, Module, In).
declared(use_module(File, Imports), Module, In) :- imported(File, Imports, Module, In).
declared(reexport(File), Module, In) :- imported(File, all, Module, In).
declared(reexport(File, Imports), Module, In) :- imported(File, Imports, Module, In).
declared(ensure_loaded(File), Module, In) :- imported(File, all, Module, In).
declared(style_check(Spec), _, _) :- style_check(Spec).
declared(encoding(Encoding), _, In) :- set_stream(In, encoding(Encoding)).
declared(set_prolog_flag(Flag, Value), _, In) :-
    Flag == var_prefix, nonvar(Value),
    transaction(( retract(prefix(In, _)), asserta(prefix(In, Value)) )).

operators(Name, _, _, _, _) :- var(Name), !.
operators(Names, Priority, Type, Module, In) :- is_list(Names), !,
    forall(member(Name, Names), operators(Name, Priority, Type, Module, In)).
operators(Module:Name, Priority, Type, _, In) :- !, operators(Name, Priority, Type, Module, In).
operators(Name, Priority, Type, Module, In) :-
    (   was(In, _) -> now(Type, Module:Name, Operator) ; true   ),
    op(Priority, Type, Module:Name),
    (   nonvar(Operator) -> asserta(was(In, Operator)) ; true   ).

now(Type, Name, op(Priority0, Type0, Name)) :-
    member(Types, [[xfx,xfy,yfx], [fy,fx], [xf,yf]]), memberchk(Type, Types), !,
    (   member(Type0, Types), current_op(Priority0, Type0, Name) -> true
    ;   Priority0 = 0, Type0 = Type
    ).

/* What a file exports matters here as far as it is syntax: operators, and
 * predicates that read quasi quotations. The file is not loaded for that. */
imported(File, _, _, _) :- var(File), !.
imported(Files, Imports, Module, In) :- is_list(Files), !,
    forall(member(File, Files), imported(File, Imports, Module, In)).
imported(File, Imports, Module, In) :-
    (   stream_property(In, file_name(From)) -> Options = [relative_to(From)] ; Options = []   ),
    absolute_file_name(File, Path,
                       [file_type(prolog), access(read), file_errors(fail)|Options]),
    exported(Path, Exports),
    forall(( member(Export, Exports), wanted(Export, Imports) ),
           (   Export = op(Priority, Type, Name) -> operators(Name, Priority, Type, Module, In)
           ;   Export = Name/4 -> ignore(load_quasi_quotation_syntax(Module:Path, Name))
           ;   true
           )).

wanted(Export, _) :- var(Export), !, fail.
wanted(_, Imports) :- Imports == all, !.
wanted(Export, except(Imports)) :- !, \+ wanted(Export, Imports).
wanted(Export, Imports) :- is_list(Imports), member(Import, Imports), \+ Import \= Export, !.

exported(Path, Exports) :-
    module_property(Module, file(Path)), !,
    module_property(Module, exports(Predicates)),
    (   module_property(Module, exported_operators(Operators)) -> true ; Operators = []   ),
    append(Operators, Predicates, Exports).
exported(Path, Exports) :-
    setup_call_cleanup(open(Path, read, In),
                       ( after_first_line(In), first_term(In, Exports) ),
                       close(In)).

first_term(In, Exports) :-
    read_term(In, Term, []),
    (   Term = (:- encoding(Encoding)) -> set_stream(In, encoding(Encoding)), first_term(In, Exports)
    ;   ( Term = (:- module(_, Exports)) ; Term = (:- module(_, Exports, _)) ), is_list(Exports) -> true
    ).

/* load_quasi_quotation_syntax(:Path, +Syntax): the module can write quotations
 * in this syntax, which the file Path defines. It has to be loaded by now, or
 * prolog:quasi_quotation_syntax/2 has to say that it can be. */
load_quasi_quotation_syntax(Module:Path, Syntax) :-
    atom(Path), atom(Syntax),
    functor(Head, Syntax, 4),
    (   module_property(Library, file(Path)) -> true
    ;   prolog:quasi_quotation_syntax(Syntax, Spec),
        absolute_file_name(Spec, Path, [file_type(prolog), access(read), file_errors(fail)]),
        use_module(Module:Path, []),
        module_property(Library, file(Path))
    ->  true
    ),
    predicate_property(Library:Head, quasi_quotation_syntax), !,
    (   Library == Module -> true ; use_module(Module:Path, [Syntax/4])   ).

/* prolog_file_directives(+Source, -Directives, +Options): the directives before
 * the first term that is none, after rewriting. Options are
 * canonical_source(-Id) and silent(+Boolean). */
prolog_file_directives(Source, Directives, Options) :-
    option(canonical_source(Id), Options, _),
    option(silent(Silent), Options, false),
    prolog_canonical_source(Source, Id0),
    Id = Id0,
    setup_call_cleanup(prolog_open_source(Id0, In),
                       directives(In, [true], Silent, Directives0),
                       prolog_close_source(In)),
    Directives = Directives0.

/* The state of each conditional part that is open, the innermost first: true
 * for what counts, false where nothing did yet, and done for the rest. If more
 * of them end than began, only what is in another one still counts. */
directives(In, State, Silent, Directives) :-
    (   State = [true|_] -> Errors = error ; Errors = quiet   ),
    catch(next_term(In, Term, Position, Places, [syntax_errors(Errors)]) -> true ; Term = none, Error, true),
    (   nonvar(Error)
    ->  told(Silent, Error),
        (   Error = error(syntax_error(_), _) -> directives(In, State, Silent, Directives)
        ;   Directives = []
        )
    ;   Term == end_of_file -> Directives = []
    ;   nonvar(Term), Term = (:- Condition), conditional(Condition, State, State1)
    ->  directives(In, State1, Silent, Directives)
    ;   State = [true|_]
    ->  catch(( expansion(In, Term, Position, Places, Expanded), obey(Expanded, In) ), Error1, true),
        (   nonvar(Error1) -> told(Silent, Error1), Directives = Directives1, More = true
        ;   only_directives(Expanded, Directives, Directives1, More)
        ),
        (   More == true -> directives(In, State, Silent, Directives1) ; Directives1 = []   )
    ;   directives(In, State, Silent, Directives)
    ).

told(_, Ball) :- Ball = unwind(_), !, throw(Ball).
told(Silent, Error) :- ( Silent == true -> true ; print_message(warning, Error) ).

only_directives(Term, Directives, Directives, false) :- var(Term), !.
only_directives([], Directives, Directives, true) :- !.
only_directives([Term|Terms], Directives, Rest, More) :- !,
    only_directives(Term, Directives, Directives1, More1),
    (   More1 == true -> only_directives(Terms, Directives1, Rest, More)
    ;   Rest = Directives1, More = false
    ).
only_directives((:- Directive), [(:- Directive)|Rest], Rest, true) :- !.
only_directives(_, Directives, Directives, false).

conditional(Condition, _, _) :- var(Condition), !, fail.
conditional(if(Goal), State, [New|State]) :-
    (   ( State = [true|_] ; State == [] ) -> ( holds(Goal) -> New = true ; New = false )
    ;   New = done
    ).
conditional(elif(Goal), State0, State) :-
    (   State0 = [false|Outer] -> ( holds(Goal) -> New = true ; New = false ), State = [New|Outer]
    ;   State0 = [_|Outer] -> State = [done|Outer]
    ;   State = State0
    ).
conditional(else, State0, State) :-
    (   State0 = [false|Outer] -> State = [true|Outer]
    ;   State0 = [_|Outer] -> State = [done|Outer]
    ;   State = State0
    ).
conditional(endif, State0, State) :- ( State0 = [_|State] -> true ; State = State0 ).

/* To look at a source must not run what is in it, so a condition holds only
 * if it asks for nothing but facts about the system. */
holds(Goal) :-
    harmless(Goal),
    prolog_load_context(module, Module),
    catch(Module:Goal, Ball, ( Ball = unwind(_) -> throw(Ball) ; fail )), !.

harmless(Goal) :- var(Goal), !, fail.
harmless(Module:Goal) :- !, atom(Module), harmless(Goal).
harmless(Goal) :- made_of(Goal, Goals), !, harmless_all(Goals).
harmless(Goal) :-
    callable(Goal), functor(Goal, Name, Arity),
    asks(Names), memberchk(Name/Arity, Names).

harmless_all([]).
harmless_all([Goal|Goals]) :- harmless(Goal), harmless_all(Goals).

made_of((A, B), [A,B]).
made_of((A ; B), [A,B]).
made_of((A -> B), [A,B]).
made_of((A *-> B), [A,B]).
made_of(\+ A, [A]).
made_of(not(A), [A]).
made_of(call(A), [A]).
made_of(once(A), [A]).
made_of(ignore(A), [A]).
made_of(forall(A, B), [A,B]).
made_of(findall(_, A, _), [A]).
made_of(catch(A, _, B), [A,B]).

asks([ true/0, fail/0, false/0, (=)/2, (\=)/2, (==)/2, (\==)/2, (@<)/2, (@>)/2, (@=<)/2, (@>=)/2,
       compare/3, (is)/2, (<)/2, (>)/2, (=<)/2, (>=)/2, (=:=)/2, (=\=)/2, var/1, nonvar/1, atom/1,
       atomic/1, number/1, integer/1, float/1, rational/1, string/1, compound/1, callable/1,
       is_list/1, ground/1, functor/3, arg/3, (=..)/2, member/2, memberchk/2, length/2, append/3,
       atom_length/2, atom_concat/3, sub_atom/5, sub_atom_icasechk/3, atomic_list_concat/3,
       atom_codes/2, atom_chars/2, atom_number/2, atom_string/2, split_string/4, upcase_atom/2,
       downcase_atom/2 ]).
asks([ current_prolog_flag/2, prolog_load_context/2, current_predicate/1, current_predicate/2,
       predicate_property/2, current_module/1, module_property/2, current_op/3, current_flag/1,
       current_arithmetic_function/1, exists_source/1, exists_source/2, source_exports/2,
       exists_file/1, exists_directory/1, absolute_file_name/2, absolute_file_name/3,
       getenv/2, statistics/2 ]).

/* read_source_term_at_location(+Stream, -Term, +Options): the term that begins
 * where the stream is, or at line(N) or offset(N). The syntax is that of
 * module(M), to which operators(List) adds. If the text is no term in it, each
 * alternate_syntax(?Syntax, +Module, -Setup, -Restore) is tried. If it still is
 * none, this fails, or with error(E) says where and why, as Offset:Message.
 * Offset is unbound if the reader does not know it. The other options are for
 * read_term/3. */
read_source_term_at_location(Stream, Term, Options) :-
    (   option(line(Line), Options) -> seek(Stream, 0, bof, _), to_line(Line, Stream)
    ;   option(offset(Offset), Options) -> seek(Stream, Offset, bof, _)
    ;   must_be(nonvar, Stream)
    ),
    option(operators(Operators), Options, []),
    is_list(Operators),
    (   option(module(Module), Options) -> true ; prolog_load_context(module, Module)   ),
    exclude(own_option, Options, Options1),
    asked(syntax_errors(error), [module(Module)|Options1], Options2),
    setup_call_cleanup(asserta(was(Stream, [])),
                       ( forall(member(op(Priority, Type, Names), Operators),
                                operators(Names, Priority, Type, Module, Stream)),
                         term_here(Stream, Module, Options2, Term0, Error)
                       ),
                       operators_as_before(Stream)),
    (   var(Error) -> Term = Term0
    ;   option(error(At:Message), Options),
        Error = error(Formal, Context),
        ignore(( nonvar(Context), arg(4, Context, At) )),
        message_to_string(error(Formal, _), Message)
    ).

own_option(Option) :-
    compound(Option), functor(Option, Name, 1), memberchk(Name, [line, offset, module, operators, error]).

to_line(Line, Stream) :-
    (   ( line_count(Stream, Now), Now >= Line ; at_end_of_stream(Stream) ) -> true
    ;   skip(Stream, 10), to_line(Line, Stream)
    ).

/* Error is that of the first way to read the text if none succeeds. */
term_here(Stream, Module, Options, Term, Error) :-
    (   stream_property(Stream, reposition(true)) -> stream_property(Stream, position(Start)) ; true   ),
    read_here(Stream, Options, Term1, Error1),
    (   var(Error1) -> Term = Term1
    ;   nonvar(Start),
        (   prolog:alternate_syntax(_, Module, Setup, Restore)
        ;   alternate_syntax(_, Module, Setup, Restore)
        ),
        set_stream_position(Stream, Start),
        setup_call_cleanup(Setup, ( read_here(Stream, Options, Term2, Error2), var(Error2) ), Restore)
    ->  Term = Term2
    ;   Error = Error1
    ).

read_here(Stream, Options, Term, Error) :-
    catch(read_term(Stream, Term, Options), Error, true),
    (   var(Error) -> true ; Error = error(syntax_error(_), _) -> true ; throw(Error)   ).

/* path_segments_atom(?Segments, ?Path): a/b/c and 'a/b/c'. */
path_segments_atom(Segments, Path) :-
    (   nonvar(Path)
    ->  atomic_list_concat([First|Rest], /, Path), foldl(after_slash, Rest, First, Segments)
    ;   atomic(Segments) -> Path = Segments
    ;   segments(Segments, Parts, []) -> atomic_list_concat(Parts, /, Path)
    ;   type_error(file_path, Segments)
    ).

after_slash(Segment, Before, Before/Segment).

segments(Segments, Parts, Rest) :-
    (   atomic(Segments) -> Parts = [Segments|Rest]
    ;   nonvar(Segments), Segments = Front/Back,
        segments(Front, Parts, Parts1), segments(Back, Parts1, Rest)
    ).

/* file_name_on_path(+File, -Name): Name is Alias(Rest) for the alias whose
 * directory leaves the least of the name, or what follows the working
 * directory. A file that is nowhere there is named by itself. */
file_name_on_path(File, Name) :-
    (   file_alias_path(Alias, Directory), atom_concat(Directory, Rest, File)
    ->  (   Alias == '.' -> Name = Rest
        ;   (   file_name_extension(Base, pl, Rest) -> true ; Base = Rest   ),
            Name =.. [Alias, Base]
        )
    ;   Name = File
    ).

/* file_alias_path(?Alias, ?Directory): Alias(.) can stand for the directory,
 * whose name ends in a slash. The longest names come first. The alias . is the
 * working directory. */
file_alias_path(Alias, Directory) :-
    aliases(Aliases),
    (   var(Directory) -> Name = Directory
    ;   sub_atom(Directory, _, 1, 0, /) -> atom_string(Name, Directory)
    ;   atom_concat(Directory, /, Name)
    ),
    member(Alias-Name, Aliases).

/* The directories are kept as long as the places and the working directory
 * remain what they are. */
:- thread_local known_aliases/3.

aliases(Aliases) :-
    findall(Alias-Place, user:file_search_path(Alias, Place), Places),
    working_directory(Here, Here),
    (   known_aliases(Here, Places0, Known), Places0 =@= Places -> Aliases = Known
    ;   findall(Alias, member(Alias-_, Places), Names0), list_to_set(Names0, Names),
        findall(Alias-Directory, ( member(Alias, Names), alias_directory(Alias, Directory) ), Found0),
        list_to_set(['.'-Here|Found0], Found),
        findall(Length-One, ( member(One, Found), One = _-Directory, atom_length(Directory, Length) ), Keyed),
        sort(1, @>=, Keyed, Sorted), pairs_values(Sorted, Aliases),
        retractall(known_aliases(_, _, _)),
        assertz(known_aliases(Here, Places, Aliases))
    ).

alias_directory(Alias, Directory) :-
    atom(Alias), Spec =.. [Alias, '.'],
    absolute_file_name(Spec, Path, [file_type(directory), access(read), file_errors(fail), solutions(all)]),
    (   sub_atom(Path, _, 1, 0, /) -> Directory = Path ; atom_concat(Path, /, Directory)   ).

/* directory_source_files(+Directory, -Files, +Options): the sources there that
 * are loaded, or with an option if(Other) all of them. With recursive(true)
 * those in the directories below it are added. The other options are for
 * absolute_file_name/3, which gives the names. */
directory_source_files(Directory, Files, Options) :-
    ( option(if(loaded), Options, loaded) -> Which = loaded ; Which = all ),
    option(recursive(Recursive), Options, false),
    absolute_file_name(Directory, Root, [file_type(directory), access(read)]),
    (   Which == loaded
    ->  (   sub_atom(Root, _, 1, 0, /) -> Below = Root ; atom_concat(Root, /, Below)   ),
        findall(File,
                ( source_file(File), atom_concat(Below, Rest, File),
                  ( Recursive == true -> true ; \+ sub_atom(Rest, _, 1, _, /) ) ),
                Files0)
    ;   exclude(about_directories, Options, Options1),
        findall(File, source_in(Root, [Root], Recursive, Options1, File), Files0)
    ),
    sort(Files0, Files).

about_directories(Option) :-
    compound(Option), functor(Option, Name, 1), memberchk(Name, [if, recursive, loaded]).

/* A link that leads back to a directory on the way is not followed. */
source_in(Directory, Above, Recursive, Options, File) :-
    directory_files(Directory, Entries),
    member(Entry, Entries), Entry \== '.', Entry \== '..',
    directory_file_path(Directory, Entry, Path),
    (   exists_directory(Path)
    ->  Recursive == true,
        \+ ( read_link(Path, _, _), member(Other, Above), same_file(Other, Path) ),
        catch(source_in(Path, [Path|Above], Recursive, Options, File), error(permission_error(_, _, _), _), fail)
    ;   file_name_extension(_, Extension, Entry), user:prolog_file_type(Extension, prolog),
        exists_file(Path),
        absolute_file_name(Path, File, Options)
    ).

/* valid_term_position(@Term, @Position): Term can have been read with this
 * layout, as the option subterm_positions/1 of read_term/2 reports it. An
 * unbound part says nothing about its subterm. A part that contradicts its
 * subterm is an error, and a wrong number of parts fails. */
valid_term_position(Term, Position) :-
    valid(Position, Term, 0, infinite), !.

valid(Position, _, _, _) :-
    var(Position), !.
valid(Position, Term, Min, Max) :-
    extent(Position, From, To),
    within(From, To, Min, Max),
    written(Position, Term), !,
    valid_parts(Position, Term, Min, Max).
valid(_, Term, _, _) :-
    existence_error(matching_rule, Term).

extent(From-To, From, To).
extent(string_position(From, To), From, To).
extent(brace_term_position(From, To, _), From, To).
extent(list_position(From, To, _, _), From, To).
extent(term_position(From, To, _, _, _), From, To).
extent(dict_position(From, To, _, _, _), From, To).
extent(parentheses_term_position(From, To, _), From, To).
extent(quasi_quotation_position(From, To, _, _, _), From, To).

within(From, To, Min, Max) :-
    integer(From),
    integer(To),
    Min =< From,
    From =< To,
    ( Max == infinite -> true ; To =< Max ).

/* The terms that each kind of layout can be of. */
written(_-_, Term) :- \+ compound(Term), \+ string(Term).
written(string_position(_, _), Term) :- is_of_type(text, Term).
written(brace_term_position(_, _, _), Term) :- compound(Term), Term = {_}.
written(list_position(_, _, _, _), Term) :- compound(Term), Term = [_|_].
written(term_position(_, _, _, _, _), _).
written(dict_position(_, _, _, _, _), Term) :- is_dict(Term).
written(parentheses_term_position(_, _, _), _).
written(quasi_quotation_position(_, _, _, _, _), _).

valid_parts(brace_term_position(From, To, Position), {Term}, _, _) :-
    valid(Position, Term, From, To).
valid_parts(parentheses_term_position(From, To, Position), Term, _, _) :-
    valid(Position, Term, From, To).
valid_parts(_-_, _, _, _).
valid_parts(string_position(_, _), _, _, _).
valid_parts(quasi_quotation_position(_, _, _, _, _), _, _, _).
valid_parts(list_position(From, To, Positions, End), List, Min, Max) :-
    valid_elements(Positions, List, Rest, From, To),
    (   End == none
    ->  ( var(Positions) -> true ; Rest == open -> true ; Rest == rest([]) )
    ;   Rest = rest(Tail) -> valid(End, Tail, Min, Max)
    ;   true
    ).
valid_parts(term_position(From, To, NameFrom, NameTo, Positions), Term, Min, Max) :-
    (   compound(Term), arg(1, Term, _)
    ->  functor(Term, Name, Arity)
    ;   compound_name_arity(Term, Name, Arity)
    ),
    valid(NameFrom-NameTo, Name, Min, Max),
    valid_arguments(Positions, 0, Arity, Term, From, To).
valid_parts(dict_position(From, To, TagFrom, TagTo, Positions), Dict, Min, Max) :-
    dict_pairs(Dict, Tag, Pairs),
    valid(TagFrom-TagTo, Tag, Min, Max),
    (   var(Positions)
    ->  true
    ;   position_keys(Positions, Keyed0),
        keysort(Keyed0, Keyed),
        valid_pairs(Keyed, Pairs, From, To)
    ).

/* What follows the elements that have a position. */
valid_elements(Positions, _, open, _, _) :-
    var(Positions), !.
valid_elements([], List, rest(List), _, _).
valid_elements([Position|Positions], List, Rest, From, To) :-
    nonvar(List),
    List = [X|List1],
    valid(Position, X, From, To),
    valid_elements(Positions, List1, Rest, From, To).

valid_arguments(Positions, _, _, _, _, _) :-
    var(Positions), !.
valid_arguments([], Arity, Arity, _, _, _).
valid_arguments([Position|Positions], I0, Arity, Term, From, To) :-
    I0 < Arity,
    I is I0+1,
    arg(I, Term, X),
    valid(Position, X, From, To),
    valid_arguments(Positions, I, Arity, Term, From, To).

/* The order of the pairs in the text is not that of the dict. */
position_keys([], []).
position_keys([Position|Positions], [Key-Position|Keyed]) :-
    nonvar(Position),
    Position = key_value_position(_, _, _, _, Key, _, _),
    nonvar(Key),
    position_keys(Positions, Keyed).

valid_pairs([], [], _, _).
valid_pairs([Key-Position|Keyed], [Key0-Value|Pairs], Min, Max) :-
    Key == Key0,
    Position = key_value_position(From, To, ColonFrom, ColonTo, _, KeyPosition, ValuePosition),
    within(From, To, Min, Max),
    within(ColonFrom, ColonTo, From, To),
    valid(KeyPosition, Key, From, To),
    valid(ValuePosition, Value, From, To),
    valid_pairs(Keyed, Pairs, Min, Max).
