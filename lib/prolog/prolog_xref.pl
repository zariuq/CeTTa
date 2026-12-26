/* What a source defines, calls, imports and says about itself. It is found by reading the source, not
 * by loading it: only directives that change the syntax are obeyed. */
:- module(prolog_xref, [
    xref_source/1, xref_source/2, xref_clean/1, xref_current_source/1, xref_done/2, xref_option/2,
    xref_called/3, xref_called/4, xref_called/5, xref_defined/3, xref_definition_line/2,
    xref_exported/2, xref_module/2, xref_uses_file/3, xref_op/2, xref_prolog_flag/4, xref_comment/3,
    xref_comment/4, xref_mode/3, xref_object_comment/4, xref_object_signature/3, xref_defined_class/3,
    xref_used_class/2, xref_built_in/1, xref_hook/1, xref_meta/2, xref_meta/3, xref_source_file/3,
    xref_source_file/4, xref_public_list/3, xref_public_list/4, xref_public_list/6,
    xref_public_list/7
]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(lists), [append/3, member/2, memberchk/2]).
:- autoload(library(option), [option/2, option/3]).
:- autoload(library(prolog_source), [prolog_canonical_source/2, prolog_close_source/1,
                                     prolog_file_directives/3, prolog_open_source/2,
                                     prolog_read_source_term/4]).
:- autoload(library(solution_sequences), [distinct/2]).
:- multifile prolog:called_by/4, prolog:called_by/2, prolog:meta_goal/2, prolog:hook/1,
             prolog:message//1, prolog:doc_compile_comment/6.

/* What is known of a source, each with its name first. A place is a line, or File:Line within a file
 * that the source includes. read_at has the time of the last change that was seen. */
:- dynamic
    read_at/2, given/2, in_module/2, shown/2, found/3, call_made/5, file/3, operator/2, flag/4, title/3,
    described/4, mode/3, passes/2, object_doc/4, signature/3, class_file/3, used_class/2.
:- thread_local reading/2.

/* ----- Reading a source ----- */

xref_source(Source) :- xref_source(Source, []).
xref_source(Source, Options) :-
    must_be(nonvar, Source), prolog_canonical_source(Source, Id),
    (   last_change(Id, Time), read_at(Id, Time) -> true
    ;   must_be(list, Options), given_options(Options, Given), with_defaults(Given, All),
        ( last_change(Id, Time) -> true ; get_time(Time) ),
        option(stream(Stream), Options, none),
        transaction(refresh(Id, Time, All, Stream))
    ).

/* Publish the new index as one revision. A failing source or hook
 * leaves the previous complete revision available. */
refresh(Id, Time, All, Stream) :-
    forget(Id),
    forall(member(Option, All), assertz(given(Id, Option))),
    look_at(Id, Stream),
    assertz(read_at(Id, Time)).
given_options([], []).
given_options([Option|Options], Given) :-
    (   compound(Option), Option =.. [Name, Value], option_kind(Name, Type)
    ->  must_be(Type, Value), Given = [Option|Given1]
    ;   Given = Given1
    ),
    given_options(Options, Given1).
option_kind(silent, boolean).
option_kind(register_called, oneof([all, non_iso, non_built_in])).
option_kind(comments, oneof([store, collect, ignore])).
option_kind(process_include, boolean).
option_kind(module, atom).
with_defaults(Given, All) :-
    findall(Option, ( member(Option, [silent(false), register_called(non_built_in), comments(collect),
                                      process_include(true)]),
                      \+ ( functor(Option, Name, 1), functor(Same, Name, 1), member(Same, Given) ) ),
            More),
    append(Given, More, All0), first_ones(All0, [], All).
first_ones([], _, []).
first_ones([Option|Options], Names, Firsts) :-
    functor(Option, Name, _),
    (   memberchk(Name, Names) -> Firsts = Firsts1 ; Firsts = [Option|Firsts1] ),
    first_ones(Options, [Name|Names], Firsts1).
last_change(Id, Time) :- atom(Id), exists_file(Id), time_file(Id, Time).

xref_clean(Source) :- prolog_canonical_source(Source, Id), forget(Id).
forget(Id) :-
    forall(member(Fact, [read_at(Id, _), given(Id, _), in_module(Id, _), shown(Id, _), found(Id, _, _),
                         call_made(Id, _, _, _, _), file(Id, _, _), operator(Id, _), flag(Id, _, _, _),
                         title(Id, _, _), described(Id, _, _, _), mode(Id, _, _), passes(Id, _),
                         object_doc(Id, _, _, _), signature(Id, _, _), class_file(Id, _, _),
                         used_class(Id, _)]),
           retractall(Fact)).

/* The flag xref tells hooks that the text is only read. */
look_at(Id, Stream) :-
    ( current_prolog_flag(xref, Before) -> true ; Before = false ),
    setup_call_cleanup(( set_prolog_flag(xref, true), retractall(told(_, _, _)) ),
                       all_terms(Id, Stream, Id, whole),
                       ( set_prolog_flag(xref, Before), retractall(told(_, _, _)) )).
all_terms(Id, Stream, File, Part) :-
    (   reading(Id, File) -> true
    ;   setup_call_cleanup(asserta(reading(Id, File), Ref),
                           read_file(Id, Stream, File, Part), erase(Ref))
    ).
read_file(Id, Stream, File, Part) :-
    ( Stream == none -> Text = File ; Text = Stream ),
    setup_call_cleanup(prolog_open_source(Text, In),
                       ( started(Id, Part), style_check(-singleton), terms(In, Id, File, Part, []) ),
                       prolog_close_source(In)).
started(Id, whole) :- given(Id, module(Module)), !, '$set_source_module'(_, Module).
started(_, _).

/* terms(+In, +Id, +File, +Part, +Conditions): Part is whole, or included for a file within the source.
 * The conditions of the conditional parts that are open stand with the innermost first. */
terms(In, Id, File, Part, Conditions) :-
    (   given(Id, comments(collect)) -> Options = [comments(Comments), variable_names(Names)]
    ;   ( given(Id, comments(store)) -> Options = [process_comment(true)] ; Options = [] ),
        Comments = []
    ),
    character_count(In, From),
    catch(prolog_read_source_term(In, Term, Expanded,
                                  [term_position(At), syntax_errors(error)|Options]),
          Error, true),
    (   nonvar(Error) -> wrong(Id, In, From, Error), Go = Conditions
    ;   stream_position_data(line_count, At, Line),
        ( Part == whole -> Place = Line ; Place = File:Line ),
        ( ( var(Comments) ; Term == end_of_file ) -> true ; comments(Comments, Id, File, Term, Names) ),
        term(Term, Expanded, In, Id, File, Place, Conditions, Go)
    ),
    ( Go == end -> true ; terms(In, Id, File, Part, Go) ).
/* wrong(+Id, +In, +From, +Error): a mistake in a term, or one that its expansion made. Without a term
 * there is no way on. */
wrong(Id, In, From, Error) :-
    ( Error = error(_, _), character_count(In, To), To > From -> true ; throw(Error) ),
    ( given(Id, silent(true)) -> true ; print_message(error, Error) ).

term(Term, _, _, _, _, _, _, end) :- Term == end_of_file, !.
term((:- Condition), _, _, Id, _, Place, Conditions0, Conditions) :-
    conditional(Condition, Conditions0, Conditions, Goal), !,
    ( var(Goal) -> true ; directive_calls(Goal, Id, Place, Goal) ).
term(Term, Expanded, _, Id, File, Place, Conditions, Conditions) :-
    accumulated(Conditions, Condition), At = at(Id, File, Place, Condition),
    ( grammar_head(Term, Head0) -> general(Head0, Head), once_found(Id, Head, dcg) ; true ),
    meant(Expanded, At).

/* conditional(+Directive, +Conditions0, -Conditions, -Goal) */
conditional(Directive, _, _, _) :- var(Directive), !, fail.
conditional(if(Goal), Cs, [Goal|Cs], Goal).
conditional(elif(Goal), [C|Cs], [(\+ C, Goal)|Cs], Goal).
conditional(else, Cs0, Cs, _) :- ( Cs0 = [C|Cs1] -> Cs = [\+ C|Cs1] ; Cs = Cs0 ).
conditional(endif, Cs0, Cs, _) :- ( Cs0 = [_|Cs1] -> Cs = Cs1 ; Cs = Cs0 ).
accumulated([], true).
accumulated([C|Cs], Condition) :-
    ( Cs == [] -> Condition = C ; accumulated(Cs, D), Condition = (C, D) ).

grammar_head((Head0 --> _), Head) :-
    nonvar(Head0), callable(Head0), Head0 \= (_, _), Head0 \= _:_, more_arguments(Head0, 2, Head).

/* meant(+Term, +At): what a term says after its expansion */
meant(Term, _) :- var(Term), !.
meant([], _) :- !.
meant([Term|Terms], At) :- is_list(Terms), \+ callable_list(Term, Terms), !,
    meant(Term, At), meant(Terms, At).
meant((:- Directive), At) :- !, directive(Directive, At).
meant((?- Directive), At) :- !, directive(Directive, At).
meant((Head :- Body), At) :- !, clause_of(Head, Body, At).
meant(Module:(Head :- Body), At) :- !, clause_of(Module:Head, Module:Body, At).
meant((Head => Body), At) :- !,
    (   nonvar(Head), Head = (Head1, Guard) -> clause_of(Head1, (Guard, Body), At)
    ;   clause_of(Head, Body, At)
    ).
meant(Head, At) :- clause_of(Head, true, At).
/* A clause for a list of files, [a, b] :- Body, is no list of terms. */
callable_list(Term, _) :- nonvar(Term), \+ callable(Term).

clause_of(Head0, Body, At) :-
    At = at(Id, _, Place, _),
    (   named(Head0, Id, Head)
    ->  general(Head, By), once_found(Id, By, local(Place)), calls(Body, from(At, By, own))
    ;   var(Head0) -> calls(Body, from(At, '<unknown>', own))
    ;   true
    ).
/* named(+Head0, +Id, -Head): without the module if it is the one of the source */
named(Head, _, _) :- var(Head), !, fail.
named(_:Module:Head0, Id, Head) :- !, named(Module:Head0, Id, Head).
named(Module:Head0, Id, Head) :- !,
    ( in_module(Id, Module) -> named(Head0, Id, Head) ; callable(Head0), Head = Module:Head0 ).
named(Head, _, Head) :- callable(Head).
general(Module:Head, Module:General) :- !, general(Head, General).
general(Head, General) :- functor(Head, Name, Arity), functor(General, Name, Arity).
/* Heads are kept with nothing but variables as arguments. */
once_found(Id, Head, How) :-
    functor(How, Kind, Arity), functor(Same, Kind, Arity),
    ( found(Id, Head, Same) -> true ; assertz(found(Id, Head, How)) ).

/* ----- Directives ----- */

directive(Directive, _) :- var(Directive), !.
directive((A, B), At) :- !, directive(A, At), directive(B, At).
directive(Module:Directive, At) :- atom(Module), !,
    At = at(Id, _, Place, _),
    (   in_module(Id, Module) -> directive(Directive, At)
    ;   var(Directive) -> true
    ;   elsewhere(Directive, Module, At) -> true
    ;   directive_calls(Module:Directive, Id, Place, true)
    ).
directive(Directive, At) :- declaration(Directive, At), !.
directive(Directive, at(Id, _, Place, _)) :- directive_calls(Directive, Id, Place, true).
/* elsewhere(+Directive, +Module, +At): a declaration in another module. Only those that make a
 * predicate known matter here. */
elsewhere((A, B), Module, At) :- directive(Module:A, At), directive(Module:B, At).
elsewhere(initialization(Goal), Module, at(Id, _, Place, _)) :-
    directive_calls(Module:Goal, Id, Place, true).
elsewhere(initialization(Goal, _), Module, At) :- elsewhere(initialization(Goal), Module, At).
elsewhere(dynamic(Specs, _), Module, At) :- elsewhere(dynamic(Specs), Module, At).
elsewhere(Declaration, Module, At) :-
    functor(Declaration, Name, Arity),
    (   Arity =:= 1, ( kind(Name) ; Name == meta_predicate )
    ->  arg(1, Declaration, Specs), Declaration1 =.. [Name, Module:Specs], declaration(Declaration1, At)
    ;   memberchk(Name, [module, export, op, set_prolog_flag, style_check, encoding, include,
                         use_module, autoload, ensure_loaded, load_files, consult, reexport,
                         use_foreign_library, '[|]'])
    ).
directive_calls(Goal, Id, Place, Condition) :-
    line_of(Place, Line), calls(Goal, from(at(Id, Id, Place, Condition), '<directive>'(Line), own)).
line_of(Place, Line) :- ( Place = _:Line0 -> Line = Line0 ; Line = Place ).

declaration(pce_autoload(Class, File), at(Id, _, _, _)) :- !,
    ( atom(Class), \+ class_file(Id, Class, _) -> assertz(class_file(Id, Class, File)) ; true ).
declaration(module(Module, Exports), at(Id, File, Place, _)) :- !,
    ( var(Module) -> true ; assertz(in_module(Id, Module)) ),
    ( is_list(Exports) -> exports(Exports, at(Id, File, Place, true)) ; true ).
declaration(module(Module, Exports, _), At) :- !, declaration(module(Module, Exports), At).
declaration(export(Exports), at(Id, _, _, _)) :- !,
    in_list(Exports, List),
    forall(( member(Export, List), head_of_spec(Export, Head) ), once_shown(Id, Head)).
declaration(op(Priority, Type, Names), at(Id, _, _, _)) :- !, operators(Names, Priority, Type, Id).
declaration(set_prolog_flag(Flag, Value), at(Id, _, Place, _)) :- !,
    ( atom(Flag) -> line_of(Place, Line), assertz(flag(Id, Flag, Value, Line)) ; true ).
declaration(style_check(_), _) :- !.
declaration(encoding(_), _) :- !.
declaration(use_foreign_library(_), _) :- !.
declaration(use_foreign_library(_, _), _) :- !.
declaration(dynamic(Specs, _), At) :- !, declaration(dynamic(Specs), At).
declaration(meta_predicate(Heads), at(Id, _, _, _)) :- !,
    in_list(Heads, List), forall(member(Head, List), declared_meta(Head, Id)).
declaration(initialization(Goal), At) :- !, started_later(Goal, initialization(Goal), At).
declaration(initialization(Goal, When), At) :- !, started_later(Goal, initialization(Goal, When), At).
declaration(include(Files), At) :- !,
    in_list(Files, List), forall(member(File, List), included(File, At)).
declaration(use_module(Files), At) :- !, uses(Files, all, At).
declaration(use_module(File, Imports), At) :- !, uses(File, Imports, At).
declaration(autoload(Files), At) :- !, uses(Files, all, At).
declaration(autoload(File, Imports), At) :- !, uses(File, Imports, At).
declaration(ensure_loaded(Files), At) :- !, uses(Files, all, At).
declaration(load_files(Files), At) :- !, uses(Files, all, At).
declaration(load_files(Files, _), At) :- !, uses(Files, all, At).
declaration(consult(Files), At) :- !, uses(Files, all, At).
declaration([File|Files], At) :- !, uses([File|Files], all, At).
declaration(reexport(Files), At) :- !, uses(Files, all, At), passed_on(Files, all, At).
declaration(reexport(File, Imports), At) :- !, uses(File, Imports, At), passed_on(File, Imports, At).
declaration(Declaration, at(Id, _, Place, _)) :-
    Declaration =.. [Kind, Specs], kind(Kind),
    in_list(Specs, List),
    forall(( member(Spec, List), head_of_spec(Spec, Head1), named(Head1, Id, Head) ),
           ( How =.. [Kind, Place],
             ( found(Id, Head, How) -> true ; assertz(found(Id, Head, How)) ),
             ( Kind == (public) -> assertz(call_made(Id, Head, '<public>'(_), true, Place)) ; true ) )).
/* kind(?Name): the declarations that make a predicate known. The others say nothing about it. */
kind(dynamic).
kind(thread_local).
kind(multifile).
kind(public).

started_later(Goal, Whole, at(Id, _, Place, _)) :-
    directive_calls(Goal, Id, Place, true),
    ( given(Id, register_called(all)) -> directive_calls_itself(Whole, Id, Place) ; true ).
directive_calls_itself(Goal, Id, Place) :-
    line_of(Place, Line), general(Goal, Called),
    once_called(Called, '<directive>'(Line), true, Place, Id).

in_list(Specs, List) :- in_list(Specs, List, []).
in_list(Specs, List, Rest) :- var(Specs), !, List = Rest.
in_list([], List, List) :- !.
in_list([A|B], List, Rest) :- !, in_list(A, List, List1), in_list(B, List1, Rest).
in_list((A, B), List, Rest) :- !, in_list(A, List, List1), in_list(B, List1, Rest).
in_list((A as _), List, Rest) :- !, in_list(A, List, Rest).
in_list(Module:(A, B), List, Rest) :- !, in_list([Module:A, Module:B], List, Rest).
in_list(Module:[A|B], List, Rest) :- !, in_list([Module:A, Module:B], List, Rest).
in_list(_:[], List, List) :- !.
in_list(A, [A|Rest], Rest).
head_of_spec(Spec, _) :- var(Spec), !, fail.
head_of_spec(Module:Spec, Module:Head) :- !, head_of_spec(Spec, Head).
head_of_spec(Name/Arity, Head) :- !, atom(Name), integer(Arity), functor(Head, Name, Arity).
head_of_spec(Name//Arity0, Head) :-
    atom(Name), integer(Arity0), Arity is Arity0+2, functor(Head, Name, Arity).

exports([], _).
exports([Export|Exports], At) :-
    At = at(Id, _, _, _),
    (   nonvar(Export), Export = op(Priority, Type, Names) -> operators(Names, Priority, Type, Id)
    ;   head_of_spec(Export, Head) -> once_shown(Id, Head)
    ;   true
    ),
    exports(Exports, At).
once_shown(Id, Head) :- ( shown(Id, Head) -> true ; assertz(shown(Id, Head)) ).
operators(Names, Priority, Type, Id) :-
    (   var(Names) -> true
    ;   is_list(Names) -> forall(member(Name, Names), operators(Name, Priority, Type, Id))
    ;   ground(op(Priority, Type)), assertz(operator(Id, op(Priority, Type, Names)))
    ).
declared_meta(Head0, Id) :- ( named(Head0, Id, Head) -> assertz(passes(Id, Head)) ; true ).

/* ----- Files ----- */

included(File, at(Id, From, _, _)) :-
    ( given(Id, silent(Silent)) -> true ; Silent = false ),
    (   xref_source_file(File, Path, From, [silent(Silent)])
    ->  assertz(file(Id, File, Path)),
        (   given(Id, process_include(true)) -> all_terms(Id, none, Path, included) ; true )
    ;   assertz(file(Id, File, '<not_found>'))
    ).

/* uses(+Files, +Imports, +At): a module gives what it exports, under its own name too if all is asked
 * for. Of a file that is no module only the place is known. */
uses(Files, _, _) :- var(Files), !.
uses(Files, Imports, At) :- is_list(Files), !, forall(member(File, Files), uses(File, Imports, At)).
uses(File, Imports, At) :-
    At = at(Id, From, Place, _),
    (   xref_source_file(File, Path0, From, [silent(true)])
    ->  assertz(file(Id, File, Path0)),
        (   public_list(Path0, Path, Module, Exports, Public, Metas, true)
        ->  (   Imports == all
            ->  findall(Op, ( member(Op, Exports), Op = op(_, _, _) ), Ops), exports(Ops, At),
                forall(( member(Spec, Public), head_of_spec(Spec, Head) ),
                       once_imported(Id, Module:Head, Path))
            ;   true
            ),
            forall(( member(Export, Exports), wanted(Export, Imports, Head) ),
                   ( once_imported(Id, Head, Path),
                     ( Imports == all -> once_imported(Id, Module:Head, Path) ; true ),
                     head_of_spec(Export, Head0), imported_meta(Metas, Head0, Head, Id) )),
            unknown(Imports, Exports, Id, Place)
        ;   true
        )
    ;   assertz(file(Id, File, '<not_found>')),
        ( given(Id, silent(true)) -> true ; print_message(warning, xref(no_file(File))) )
    ).
once_imported(Id, Head, Path) :-
    ( found(Id, Head, imported(Path)) -> true ; assertz(found(Id, Head, imported(Path))) ).
/* imported_meta(+Metas, +Head0, +Head, +Id): what is declared of Head0 holds for the name Head. */
imported_meta(Metas, Head0, Head, Id) :-
    functor(Head0, Name, Arity), functor(Spec, Name, Arity),
    (   memberchk(Spec, Metas)
    ->  Spec =.. [_|Args], functor(Head, Name1, _), Spec1 =.. [Name1|Args], assertz(passes(Id, Spec1))
    ;   true
    ).
/* wanted(+Export, +Imports, -Head): under the name that it gets */
wanted(Export, Imports, Head) :-
    nonvar(Imports), head_of_spec(Export, Head0),
    (   Imports == all -> Head = Head0
    ;   Imports = except(Without)
    ->  (   renamed(Head0, Without, Name) -> Name \== none, Head0 =.. [_|As], Head =.. [Name|As]
        ;   Head = Head0
        )
    ;   is_list(Imports), member(Import, Imports), nonvar(Import),
        (   Import = (Spec as Name) -> head_of_spec(Spec, Head0), Head0 =.. [_|As], Head =.. [Name|As]
        ;   head_of_spec(Import, Head0), Head = Head0
        )
    ).
renamed(Head, Without, Name) :-
    is_list(Without), member(Import, Without), nonvar(Import),
    ( Import = (Spec as Name0) -> Name = Name0 ; Spec = Import, Name = none ),
    head_of_spec(Spec, Head1), Head1 =@= Head, !.
/* What a list of imports names and the file does not export is called and not defined. */
unknown(Imports, Exports, Id, Place) :-
    (   is_list(Imports)
    ->  line_of(Place, Line),
        forall(( member(Import, Imports), nonvar(Import),
                 ( Import = (Spec as _) -> true ; Spec = Import ), head_of_spec(Spec, Head),
                 \+ ( member(Export, Exports), head_of_spec(Export, Head1), Head1 =@= Head ) ),
               once_called(Head, '<directive>'(Line), true, Place, Id))
    ;   true
    ).
passed_on(Files, Imports, At) :-
    (   var(Files) -> true
    ;   is_list(Files) -> forall(member(File, Files), passed_on(File, Imports, At))
    ;   At = at(Id, From, _, _), xref_source_file(Files, Path0, From, [silent(true)]),
        public_list(Path0, _, _, Exports, _, _, true)
    ->  forall(( member(Export, Exports), wanted(Export, Imports, Head) ), once_shown(Id, Head))
    ;   true
    ).

xref_source_file(Spec, File, From) :- xref_source_file(Spec, File, From, []).
xref_source_file(Spec, File, From, Options) :-
    (   nonvar(Spec), atom(From), \+ is_stream(From), file_directory_name(From, Directory),
        absolute_file_name(Spec, File0, [relative_to(Directory), file_type(prolog), access(read),
                                         file_errors(fail)])
    ->  File = File0
    ;   nonvar(Spec),
        absolute_file_name(Spec, File0, [file_type(prolog), access(read), file_errors(fail)])
    ->  File = File0
    ;   option(silent(true), Options) -> fail
    ;   print_message(warning, xref(no_file(Spec))), fail
    ).

xref_public_list(Spec, From, Options) :-
    option(silent(Silent), Options, false),
    xref_source_file(Spec, File, From, [silent(true)]),
    public_list(File, Path0, Module0, Exports0, Public0, Meta0, Silent),
    option(path(Path), Options, _), option(module(Module), Options, _),
    option(exports(Exports), Options, _), option(public(Public), Options, _),
    option(meta(Meta), Options, _),
    [Path, Module, Exports, Public, Meta] = [Path0, Module0, Exports0, Public0, Meta0].
xref_public_list(File, Path, Exports, From) :-
    xref_public_list(File, From, [path(Path), exports(Exports)]).
xref_public_list(File, Path, Module, Exports, Meta, From) :-
    xref_public_list(File, From, [path(Path), module(Module), exports(Exports), meta(Meta)]).
xref_public_list(File, Path, Module, Exports, Public, Meta, From) :-
    xref_public_list(File, From, [path(Path), module(Module), exports(Exports), public(Public),
                                  meta(Meta)]).
/* public_list(+File, -Path, -Module, -Exports, -Public, -Meta, +Silent): what the directives at the
 * beginning of a file say. It is kept until the file changes. */
:- dynamic public_part/6.
public_list(File, Path, Module, Exports, Public, Meta, Silent) :-
    time_file(File, Time),
    (   public_part(File, Time, Module0, Exports0, Public0, Meta0) -> true
    ;   prolog_file_directives(File, Directives, [silent(Silent)]),
        Directives = [(:- First)|Rest],
        ( First = module(Module0, Exports1) -> true ; First = module(Module0, Exports1, _) ),
        is_list(Exports1),
        more_exports(Rest, File, Exports2), append(Exports1, Exports2, Exports0),
        findall(Head, ( member((:- public(Ps)), Rest), in_list(Ps, List), member(Head, List) ),
                Public0),
        findall(Head, ( member((:- meta_predicate(Ms)), Rest), in_list(Ms, List), member(Head, List) ),
                Meta0),
        retractall(public_part(File, _, _, _, _, _)),
        assertz(public_part(File, Time, Module0, Exports0, Public0, Meta0))
    ),
    Path = File, Module = Module0, Exports = Exports0, Public = Public0, Meta = Meta0.
more_exports([], _, []).
more_exports([(:- Directive)|Directives], File, Exports) :-
    (   passes_on(Directive, Files, Imports), in_list(Files, List)
    ->  findall(Export, ( member(Spec, List), xref_source_file(Spec, Path, File, [silent(true)]),
                          Path \== File, public_list(Path, _, _, Exports0, _, _, true),
                          member(Export0, Exports0), given_on(Export0, Imports, Export) ), Exports1),
        append(Exports1, Exports2, Exports)
    ;   Directive = export(Specs) -> in_list(Specs, List), append(List, Exports2, Exports)
    ;   Exports = Exports2
    ),
    more_exports(Directives, File, Exports2).
passes_on(reexport(Files), Files, all).
passes_on(reexport(File, Imports), File, Imports).
given_on(Export, Imports, Given) :-
    (   Export = op(_, _, _) -> Imports == all, Given = Export
    ;   wanted(Export, Imports, Head), functor(Head, Name, Arity), Given = Name/Arity
    ).

/* ----- Calls ----- */

/* calls(+Goal, +Call) notes what Goal calls. Call is from(At, By, Module), the module being own for
 * that of the source. An equation is solved, so that G = a(1), call(G) is a call of a/1. If the
 * branches of a disjunction give a variable different values, it keeps them all as its attribute. */
calls(Goal, Call) :- var(Goal), !,
    ( get_attr(Goal, prolog_xref, Values) -> each_called(Values, Call) ; true ).
calls((A, B), Call) :- !, calls(A, Call), calls(B, Call).
calls((A ; B), Call) :- !, branches(A, B, Call).
calls((A | B), Call) :- !, branches(A, B, Call).
calls(Module:Goal, from(At, By, _)) :- !,
    (   atom(Module)
    ->  At = at(Id, _, _, _), ( in_module(Id, Module) -> M = own ; M = Module ),
        calls(Goal, from(At, By, M))
    ;   true
    ).
calls('@'(Goal, Module), Call) :- !, noted('@'(Goal, Module), Call), calls(Goal, Call).
calls(Goal, _) :- ( string(Goal) ; \+ callable(Goal) ), !.
calls(_^Goal, Call) :- !, calls(Goal, Call).
calls(A = B, Call) :- !, noted(A = B, Call), ( unify_with_occurs_check(A, B) -> true ; true ).
calls(Goal, Call) :-
    noted(Goal, Call), ( called_from(Goal, Call, Called) -> each_called(Called, Call) ; true ).
branches(A, B, Call) :-
    term_variables(A-B, Vs), findall(Vs, calls(A, Call), As), findall(Vs, calls(B, Call), Bs),
    append(As, Bs, Rows), values(Vs, Rows).
/* values(+Variables, +Rows): what the branches made of the variables. A variable that has values from
 * before still begins with them in each row. */
values([], _).
values([V|Vs], Rows) :-
    ( get_attr(V, prolog_xref, Before) -> length(Before, N) ; Before = [], N = 0 ),
    firsts(Rows, N, New, Rows1),
    ( New == [] -> true ; append(Before, New, Values), put_attr(V, prolog_xref, Values) ),
    values(Vs, Rows1).
firsts([], _, [], []).
firsts([[V|Row]|Rows], N, New, [Row|Rows1]) :-
    (   nonvar(V) -> New = [V|New1]
    ;   get_attr(V, prolog_xref, Values)
    ->  length(Before, N), append(Before, Later, Values), append(Later, New1, New)
    ;   New = New1
    ),
    firsts(Rows, N, New1, Rows1).
attr_unify_hook(_, _).

each_called([], _).
each_called([Called|More], Call) :- called(Called, Call), each_called(More, Call).
called(Called, Call) :- var(Called), !, calls(Called, Call).
called(Goal+N, Call) :- !,
    (   var(Goal), get_attr(Goal, prolog_xref, Values)
    ->  forall(member(Value, Values), called(Value+N, Call))
    ;   more_arguments(Goal, N, Goal1) -> calls(Goal1, Call)
    ;   true
    ).
called(//(Body), Call) :- !, grammar(Body, Call).
called(Goal, Call) :- calls(Goal, Call).
/* more_arguments(+Goal, +N, -Goal1): fails for what is not known enough */
more_arguments(Goal, _, _) :- var(Goal), !, fail.
more_arguments(Module:Goal, N, Module:Goal1) :- !, more_arguments(Goal, N, Goal1).
more_arguments(Goal, N, Goal1) :-
    callable(Goal), length(More, N), Goal =.. [Name|As], append(As, More, Bs), Goal1 =.. [Name|Bs].

/* A grammar body that phrase/2,3 gets as a term */
grammar(Body, _) :- var(Body), !.
grammar((A, B), Call) :- !, grammar(A, Call), grammar(B, Call).
grammar((A ; B), Call) :- !, grammar(A, Call), grammar(B, Call).
grammar((A | B), Call) :- !, grammar(A, Call), grammar(B, Call).
grammar((A -> B), Call) :- !, grammar(A, Call), grammar(B, Call).
grammar((A *-> B), Call) :- !, grammar(A, Call), grammar(B, Call).
grammar(\+ A, Call) :- !, grammar(A, Call).
grammar({Goal}, Call) :- !, calls(Goal, Call).
grammar(!, _) :- !.
grammar([], _) :- !.
grammar([_|_], _) :- !.
grammar(Text, _) :- string(Text), !.
grammar(Body, Call) :-
    (   compound(Body), Body =.. [call, Goal|As], nonvar(Goal), length(As, L), M is L+2
    ->  called(Goal+M, Call)
    ;   more_arguments(Body, 2, Goal) -> calls(Goal, Call)
    ;   true
    ).

/* noted(+Goal, +Call): one call for a predicate from each clause, unless the options leave it out */
noted(Goal, from(at(Id, _, Place, Condition), By, Module)) :-
    ( Module == own -> classes(Goal, Id) ; true ),
    general(Goal, General), about(General, Id, LeftOut, _),
    (   LeftOut == true -> true
    ;   ( Module == own -> Called = General ; Called = Module:General ),
        once_called(Called, By, Condition, Place, Id)
    ).
once_called(Called, By, Condition, Place, Id) :-
    (   call_made(Id, Called, By0, _, Place), By0 =@= By -> true
    ;   assertz(call_made(Id, Called, By, Condition, Place))
    ).
/* about(+Head, +Id, -LeftOut, -Spec): whether calls of a predicate are left out, and what the system
 * says it does with its arguments, or none. It is asked once for all calls that a source has. */
:- dynamic told/3.
about(Head, Id, LeftOut, Spec) :-
    (   told(Head, LeftOut0, Spec0) -> true
    ;   (   given(Id, register_called(Which)), left_out(Which, Head) -> LeftOut0 = true
        ;   LeftOut0 = false
        ),
        ( spec_of(Head, Spec1) -> Spec0 = Spec1 ; Spec0 = none ),
        assertz(told(Head, LeftOut0, Spec0))
    ),
    LeftOut = LeftOut0, Spec = Spec0.
left_out(non_built_in, Head) :- xref_built_in(Head).
left_out(non_iso, Head) :- catch(predicate_property(system:Head, iso), _, fail).
/* What a library exports counts as the library's, even if the system has it without loading the file,
 * apart from a few that belong to both. */
xref_built_in(Goal) :-
    nonvar(Goal), callable(Goal), Goal \= _:_, functor(Goal, Name, Arity), functor(Head, Name, Arity),
    predicate_property(system:Head, built_in),
    (   '$in_library'(Name, Arity, _)
    ->  memberchk(Name/Arity, [memberchk/2, term_variables/3, cyclic_term/1, term_hash/2, term_hash/4,
                               term_factorized/3, term_factorized/4, fast_read/2, fast_write/2,
                               unwrap_predicate/2])
    ;   \+ memberchk(Name/Arity, [dif/2, numbervars/1, chdir/1, with_output_to/3, (:)/2])
    ),
    !.

/* called_from(+Goal, +Call, -Called): what Goal calls, as goals, Goal+N and //(Body). Hooks of a
 * program come first, then declarations of the source and of the files it uses. */
called_from(Goal, from(at(Id, _, _, _), _, Module), Called) :-
    general(Goal, Head),
    (   by_hook(Goal, Id, Module, Called0) -> Called = Called0
    ;   declared(Head, Id, Module, Spec) -> with_arguments(Goal, Spec, Called)
    ;   undeclared(Goal, Called0) -> Called = Called0
    ;   about(Head, Id, _, Spec), Spec \== none, arguments(Goal, Spec, Called)
    ).
by_hook(Goal, Id, Module0, Called) :-
    ( Module0 \== own -> Module = Module0 ; in_module(Id, Module) -> true ; Module = user ),
    (   prolog:called_by(Goal, _, Module, Called) -> true
    ;   prolog:called_by(Goal, Called) -> true
    ),
    is_list(Called).
declared(Head, Id, Module, Spec) :-
    functor(Head, Name, Arity), functor(Spec, Name, Arity),
    ( Module == own -> passes(Id, Spec) ; passes(Id, Module:Spec) ), !.
undeclared(Goal, Called) :- ( prolog:meta_goal(Goal, Called) ; special(Goal, Called) ), !.
spec_of(Head, Spec) :-
    functor(Head, Name, Arity), functor(Spec0, Name, Arity),
    (   spec(Spec0) -> Spec = Spec0
    ;   catch(predicate_property(user:Spec0, meta_predicate(Spec)), error(_, _), fail)
    ).

xref_meta(Source, Goal, Called) :-
    ( prolog_canonical_source(Source, Id) -> true ; Id = Source ),
    (   nonvar(Goal) -> meta_goal(Goal, Id, Called)
    ;   passes(Id, Spec), Spec \= _:_, general(Spec, Goal), with_arguments(Goal, Spec, Called)
    ;   known_meta(Goal, Called)
    ).
xref_meta(Goal, Called) :-
    ( nonvar(Goal) -> meta_goal(Goal, none, Called) ; known_meta(Goal, Called) ).
known_meta(Goal, Called) :-
    (   special(Goal, Called)
    ;   (   spec(Spec), general(Spec, Goal)
        ;   predicate_property(system:Goal, meta_predicate(Spec)), general(Goal, Same), \+ spec(Same)
        ),
        arguments(Goal, Spec, Called)
    ).
meta_goal(Goal, Id, Called) :-
    callable(Goal), Goal \= _:_, general(Goal, Head),
    (   declared(Head, Id, own, Spec) -> with_arguments(Goal, Spec, Called)
    ;   undeclared(Goal, Called0) -> Called = Called0
    ;   spec_of(Head, Spec), arguments(Goal, Spec, Called)
    ).
/* special(?Goal, -Called): what no declaration says */
special((A, B), [A, B]).
special((A ; B), [A, B]).
special((A | B), [A, B]).
special((A -> B), [A, B]).
special((A *-> B), [A, B]).
special(\+ A, [A]).
special(clause(Head, _), [Head]).
special(clause(Head, _, _), [Head]).
special(retract(Clause), [Head]) :- ( nonvar(Clause), Clause = (Head :- _) -> true ; Head = Clause ).
special(prolog_listen(Channel, Goal), [Called]) :- listener(Channel, Goal, Called).
special(prolog_listen(Channel, Goal, _), [Called]) :- listener(Channel, Goal, Called).
/* listener(+Channel, +Goal, -Called): what a channel adds to the goals that listen to it */
listener(Channel, Goal, Called) :-
    nonvar(Channel),
    (   ( Channel = _/_ ; Channel = _:_/_ ) -> Called = Goal+2
    ;   member(Channel-N, [abort-0, this_thread_exit-0, erase-1, frame_finished-1, thread_exit-1,
                           break-3])
    ->  ( N =:= 0 -> Called = Goal ; Called = Goal+N )
    ).
/* Predicates that programs call though this system may not have them, and two whose declaration says
 * less than it could */
spec(when(0, 0)).
spec(on_signal(?, ?, 1)).
spec(thread_create(0, ?)).
spec(thread_create(0, ?, ?)).
spec(thread_signal(?, 0)).
spec(thread_at_exit(0)).
spec(thread_idle(0, ?)).
spec(call_with_depth_limit(0, ?, ?)).
spec(engine_create(?, 0, ?)).
spec(engine_create(?, 0, ?, ?)).
spec(call_with_inference_limit(0, ?, ?)).
spec(call_with_time_limit(?, 0)).
spec(alarm(?, 0, ?)).
spec(alarm(?, 0, ?, ?)).
spec(tnot(0)).
spec(not_exists(0)).
spec(call_delays(0, ?)).
spec(undo(0)).
spec(profile(0)).
spec(profile(0, ?)).
spec(coverage(0)).
spec(coverage(0, ?)).
spec(show_coverage(0)).
spec(show_coverage(0, ?)).
spec(notrace(0)).

/* arguments(+Goal, +Spec, -Called) fails if no argument is called; quantifiers are for the system. */
arguments(Goal, Spec, Called) :-
    Goal =.. [_|As], Spec =.. [_|Ss], arguments_of(As, Ss, system, Called), Called \== [].
with_arguments(Goal, Spec, Called) :-
    Goal =.. [_|As], Spec =.. [_|Ss], arguments_of(As, Ss, source, Called).
arguments_of([], [], _, []).
arguments_of([A|As], [S|Ss], Whose, Called) :-
    (   integer(S) -> ( S =:= 0 -> Called = [A|Called1] ; Called = [A+S|Called1] )
    ;   S == (^) -> ( Whose == system -> without_quantifiers(A, B) ; B = A ), Called = [B|Called1]
    ;   S == (//) -> Called = [//(A)|Called1]
    ;   Called = Called1
    ),
    arguments_of(As, Ss, Whose, Called1).
without_quantifiers(A, B) :- ( nonvar(A), A = _^C -> without_quantifiers(C, B) ; B = A ).

/* ----- What a program asks ----- */

/* source(?Source, -Id): the name under which its facts are kept */
source(Source, Id) :-
    (   ( var(Source) ; read_at(Source, _) ) -> Id = Source
    ;   prolog_canonical_source(Source, Id)
    ).

xref_current_source(Source) :- source(Source, Id), read_at(Id, _).
xref_done(Source, Time) :- source(Source, Id), read_at(Id, Time).
xref_option(Source, Option) :- source(Source, Id), given(Id, Option).
xref_module(Source, Module) :- source(Source, Id), in_module(Id, Module).
xref_exported(Source, Head) :- source(Source, Id), shown(Id, Head).
xref_defined(Source, Goal, How) :- source(Source, Id), found(Id, Goal, How).
xref_called(Source, Called, By) :-
    source(Source, Id), distinct(Id-Called-By, call_made(Id, Called, By, _, _)).
xref_called(Source, Called, By, Condition) :-
    source(Source, Id), distinct(Id-Called-By, call_made(Id, Called, By, Condition, _)).
xref_called(Source, Called, By, Condition, Line) :-
    source(Source, Id), call_made(Id, Called, By, Condition, Line).
xref_uses_file(Source, Spec, Path) :- source(Source, Id), file(Id, Spec, Path).
xref_op(Source, Operator) :- source(Source, Id), operator(Id, Operator).
xref_prolog_flag(Source, Flag, Value, Line) :- source(Source, Id), flag(Id, Flag, Value, Line).
xref_comment(Source, Title, Comment) :- source(Source, Id), title(Id, Title, Comment).
xref_comment(Source, Head, Summary, Comment) :-
    source(Source, Id), described(Id, Head, Summary, Comment).
xref_mode(Source, Mode, Determinism) :- source(Source, Id), mode(Id, Mode, Determinism).

xref_definition_line(local(Line), Line).
xref_definition_line(dynamic(Line), Line).
xref_definition_line(thread_local(Line), Line).
xref_definition_line(multifile(Line), Line).
xref_definition_line(public(Line), Line).
xref_definition_line(constraint(Line), Line).
xref_definition_line(foreign(Line), Line).

/* The constructor and compound arguments of an object specification
 * name classes. An atomic argument is a value. */
classes(new(_, Spec), Id) :- !,
    ( atom(Spec) -> class_use(Id, Spec) ; object_term(Spec, Id) ).
classes(send(Receiver, _), Id) :- !, object_term(Receiver, Id).
classes(get(Receiver, _, _), Id) :- !, object_term(Receiver, Id).
classes(_, _).

object_term(Term, Id) :-
    (   compound(Term), Term \= _:_
    ->  compound_name_arguments(Term, Name, Args),
        class_use(Id, Name), forall(member(Arg, Args), object_term(Arg, Id))
    ;   true
    ).
class_use(Id, Name) :-
    ( used_class(Id, Name) -> true ; assertz(used_class(Id, Name)) ).

xref_object_comment(Source, Object, Summary, Comment) :-
    source(Source, Id), object_doc(Id, Object, Summary, Comment).
xref_object_signature(Source, Object, Signature) :-
    source(Source, Id), signature(Id, Object, Signature).
xref_defined_class(Source, Class, file(File)) :- source(Source, Id), class_file(Id, Class, File).
xref_used_class(Source, Class) :- source(Source, Id), used_class(Id, Class).

/* Predicates that the system calls if a program defines them */
xref_hook(Hook) :- ( prolog:hook(Hook) ; hook_name(Hook) ).
hook_name(Hook) :-
    member(Module-Specs,
           [any-[attr_portray_hook/2, attr_unify_hook/2, attribute_goals/3, goal_expansion/2,
                 goal_expansion/4, resource/3, term_expansion/2, term_expansion/4],
            user-[exception/3, expand_answer/2, expand_query/4, file_search_path/2, library_directory/1,
                  message_hook/3, portray/1, prolog_clause_name/2, prolog_list_goal/1,
                  prolog_predicate_name/2, prolog_trace_interception/4],
            prolog-[called_by/2, called_by/4, debug_control_hook/1, error_message/3, expand_answer/3,
                    general_exception/2, help_hook/1, hook/1, locate_clauses/2, message/3,
                    message_action/2, message_context/3, message_line_element/2, message_location/3,
                    meta_goal/2, predicate_summary/2, prolog_exception_hook/5, residual_goals/2],
            predicate_options-[option_decl/3], prolog_edit-[load/0, locate/3],
            sandbox-[safe_directive/1, safe_global_variable/1, safe_meta/2, safe_meta_predicate/1,
                     safe_primitive/1, safe_prolog_flag/2]]),
    member(Name/Arity, Specs), functor(Head, Name, Arity),
    ( Module == any -> Hook = Head ; Hook = Module:Head ).

/* ----- Comments that describe -----
 *
 * %! and %% begin lines with the ways to call a predicate, which plain comment lines follow, and so
 * does the first paragraph of a block that begins with two stars. The ways are terms, the last one
 * with or without a full stop. A block can also have the title of the module or of a section. */
:- op(650, fx, xref_modes:(+)), op(650, fx, xref_modes:(-)), op(650, fx, xref_modes:(?)),
   op(650, fx, xref_modes:(:)), op(650, fx, xref_modes:(@)), op(650, fx, xref_modes:(!)),
   op(650, fx, xref_modes:(--)), op(650, fx, xref_modes:(++)), op(0, yfx, xref_modes:(//)),
   op(100, xf, xref_modes:(//)).

comments([], _, _, _, _).
comments([At-Comment|Comments], Id, File, Term, Names) :-
    (   describes(Comment, Heads, Lines)
    ->  (   Comments == [] -> Following = Term ; true ),
        (   object_comment(Id, File, At, Comment, Following, Names) -> true
        ;   ignore(description(Heads, Lines, Comment, in(Id, File, At))) )
    ;   true
    ),
    comments(Comments, Id, File, Term, Names).

/* A comment compiler sees the following term only for the last
 * comment. Its variable names still name the variables of that term. */
object_comment(Id, File, At, Comment, Term, Names) :-
    predicate_property(prolog:doc_compile_comment(_,_,_,_,_,_), number_of_clauses(N)), N > 0,
    stream_position_data(line_count, At, Line),
    comment_lines(Comment, Lines),
    prolog:doc_compile_comment(Comment, Lines, File:Line, Term, Names, Items),
    forall(member(Item, Items), note_object(Id, Item)).

note_object(Id, object(Key, Summary, Text)) :- !, assertz(object_doc(Id, Key, Summary, Text)).
note_object(Id, signature(Key, Spec)) :- !, assertz(signature(Id, Key, Spec)).
note_object(_, _).

comment_lines(Comment, Lines) :-
    (   sub_string(Comment, 0, 3, _, "/**")
    ->  string_length(Comment, N), Len is N-5, sub_string(Comment, 3, Len, 2, Text),
        split_string(Text, "\n", "", Blocks), indented(Blocks, 3, 0'*, Lines0),
        ( append(Lines, [_-[]], Lines0) -> true ; Lines = Lines0 )
    ;   split_string(Comment, "\n", "", Blocks), indented(Blocks, 0, 0'%, Lines)
    ).
indented([], _, _, []).
indented([S|Ss], Start, Prefix, [Count-Codes|Lines]) :-
    string_codes(S, All), spaces(All, Start, N, Rest),
    ( Rest = [Prefix|Tail] -> Next is N+1, spaces(Tail, Next, Count, Codes)
    ; Count = N, Codes = Rest ),
    indented(Ss, 0, Prefix, Lines).
spaces([32|Cs], N, Count, Codes) :- !, Next is N+1, spaces(Cs, Next, Count, Codes).
spaces([9|Cs], N, Count, Codes) :- !, Next is (N//8+1)*8, spaces(Cs, Next, Count, Codes).
spaces(Cs, Count, Count, Cs).

/* describes(+Comment, -Heads, -Lines): the lines with ways to call, and those of the text */
describes(Comment, Heads, Lines) :-
    sub_string(Comment, 0, 2, _, Sign), sign_line(Sign, Next), sub_string(Comment, 2, 1, _, Next), !,
    split_string(Comment, "\n", " \t\r", Ls), head_lines(Ls, Heads, Ls1), text_lines(Ls1, Lines).
describes(Comment, [Head|Heads], Lines) :-
    sub_string(Comment, 0, 3, _, "/**"), sub_string(Comment, 3, 1, _, Next),
    memberchk(Next, [" ", "\t", "\n"]),
    string_length(Comment, N), M is N-5, sub_string(Comment, 3, M, _, Inner),
    split_string(Inner, "\n", " \t\r", [First|Ls]),
    (   First == "" -> without_stars(Ls, Ms0), leading(Ms0, [Head|Ms]) ; Head = First, Ms = Ls ),
    paragraph(Ms, Heads, Ls1), without_stars(Ls1, Lines).
sign_line("%!", _).
sign_line("%%", " ").
sign_line("%%", "\t").
head_lines([L|Ls], Heads, Rest) :-
    (   ( string_concat("%!", T, L) ; string_concat("%%", T, L) )
    ->  Heads = [T|Heads1], head_lines(Ls, Heads1, Rest)
    ;   Heads = [], Rest = [L|Ls]
    ).
head_lines([], [], []).
text_lines([], []).
text_lines([L|Ls], [T|Ts]) :-
    (   ( string_concat("%!", T0, L) ; string_concat("%%", T0, L) ; string_concat("%", T0, L) )
    ->  split_string(T0, "", " \t", [T])
    ;   T = L
    ),
    text_lines(Ls, Ts).
without_stars([], []).
without_stars([L|Ls], [M|Ms]) :-
    ( string_concat("*", T, L) -> split_string(T, "", " \t", [M]) ; M = L ), without_stars(Ls, Ms).
leading([L|Ls], Ms) :- ( L == "" -> leading(Ls, Ms) ; Ms = [L|Ls] ).
/* paragraph(+Lines, -First, -Rest): up to an empty line, which can have a star */
paragraph([], [], []).
paragraph([L|Ls], First, Rest) :-
    (   ( L == "" ; L == "*" ) -> First = [], Rest = Ls
    ;   First = [L|First1], paragraph(Ls, First1, Rest)
    ).

description([First|_], _, Comment, in(Id, _, _)) :-
    split_string(First, "", " \t", [First1]), sub_string(First1, 0, 1, _, "<"), !,
    string_concat("<module>", Title0, First1),
    split_string(Title0, "", " \t", [Title1]), atom_string(Title, Title1),
    ( title(Id, Title, _) -> true ; assertz(title(Id, Title, Comment)) ).
description(Heads, Lines, Comment, In) :-
    In = in(Id, _, _),
    atomic_list_concat(Heads, '\n', Text), ways(Text, Terms), modes(Terms, In, Modes), Modes \== [],
    summary(Lines, Summary),
    forall(member(Mode-Determinism, Modes),
           ( assertz(mode(Id, Mode, Determinism)), general(Mode, Head0),
             ( ( in_module(Id, _) ; Head0 = _:_ ) -> Head = Head0 ; Head = user:Head0 ),
             (   described(Id, Head, _, Comment) -> true
             ;   assertz(described(Id, Head, Summary, Comment))
             ) )).
/* ways(+Text, -Terms) fails if there is anything else in the text. */
ways(Text, Terms) :-
    split_string(Text, "", " \t\n", [Text1]),
    ( string_concat(_, ".", Text1) -> Text2 = Text1 ; string_concat(Text1, " .", Text2) ),
    setup_call_cleanup(open_string(Text2, In), catch(all_ways(In, Terms), error(_, _), fail),
                       close(In)).
all_ways(In, Terms) :-
    read_term(In, Term, [variable_names(Names), term_position(At), module(xref_modes)]),
    (   Term == end_of_file -> Terms = []
    ;   stream_position_data(line_count, At, Line), Terms = [way(Term, Names, Line)|Terms1],
        all_ways(In, Terms1)
    ).
modes([], _, []).
modes([Way|Terms], In, Modes) :-
    Way = way(Term, _, _),
    ( mode_of(Term, Mode) -> Modes = [Mode|Modes1] ; no_mode(Way, In), Modes = Modes1 ),
    modes(Terms, In, Modes1).
no_mode(way(Term, Names, Line1), in(Id, File, At)) :-
    (   given(Id, silent(true)) -> true
    ;   stream_position_data(line_count, At, Line0), Line is Line0+Line1-1,
        ( nb_current('$reading', Now) -> true ; Now = [] ),
        b_setval('$reading', File:Line),
        \+ \+ ( named_as(Names), print_message(warning, xref(no_mode(Term))) ),
        b_setval('$reading', Now)
    ).
named_as([]).
named_as([Name=Name|Names]) :- named_as(Names).
mode_of(Term, Mode-Determinism) :-
    nonvar(Term),
    ( Term = (Head is Determinism) -> true ; Head = Term, Determinism = unknown ),
    atom(Determinism),
    memberchk(Determinism, [det, semidet, nondet, multi, failure, undefined, unknown]),
    mode_of_head(Head, [], Mode).
mode_of_head(Head, _, _) :- var(Head), !, fail.
mode_of_head(Module:Head, More, Module:Mode) :- !, atom(Module), mode_of_head(Head, More, Mode).
mode_of_head(//(Head), _, Mode) :- !, mode_of_head(Head, [?(list), ?(list)], Mode).
mode_of_head(Head, More, Mode) :-
    callable(Head), Head =.. [Name|As], kinds_of(As, Ks0), append(Ks0, More, Ks), Mode =.. [Name|Ks].
kinds_of([], []).
kinds_of([A|As], [K|Ks]) :- kind_of(A, K), kinds_of(As, Ks).
kind_of(A, K) :-
    (   nonvar(A), A =.. [Sign, B], memberchk(Sign, [+, -, ?, :, @, !, --, ++, //])
    ->  type_of(B, Type), K =.. [Sign, Type]
    ;   type_of(A, Type), K = ?(Type)
    ).
type_of(A, Type) :- ( var(A) -> Type = any ; A = B:Type, var(B) ).

/* summary(+Lines, -Summary): the first sentence, with one blank between its words. It ends with a mark
 * after which there is a blank, but not with three stops. */
summary(Lines, Summary) :-
    leading_text(Lines, Words), sentence(Words, Words1, Mark),
    atomic_list_concat(Words1, ' ', Text), string_concat(Text, Mark, Summary).
leading_text([], []).
leading_text([L|Ls], Words) :- ( L == "" -> leading_text(Ls, Words) ; words_of([L|Ls], Words) ).
words_of([], []).
words_of([L|Ls], Words) :-
    (   ( L == "" ; sub_string(L, 0, 1, _, "@") ) -> Words = []
    ;   split_string(L, " \t", " \t", Ws), without_empty(Ws, Words, Words1), words_of(Ls, Words1)
    ).
without_empty([], Rest, Rest).
without_empty([W|Ws], Words, Rest) :-
    ( W == "" -> Words = Words1 ; Words = [W|Words1] ), without_empty(Ws, Words1, Rest).
sentence([], [], "").
sentence([W|Ws], Words, Mark) :-
    (   sub_string(W, _, 1, 0, End), memberchk(End, [".", "?", "!"]),
        ( Ws == [] -> true ; \+ string_concat(_, "..", W) )
    ->  Words = [W], Mark = ""
    ;   Ws == [] -> Words = [W], Mark = "."
    ;   Words = [W|Words1], sentence(Ws, Words1, Mark)
    ).

/* ----- Messages ----- */

prolog:message(xref(no_file(Spec))) --> [ 'file `~p\' does not exist'-[Spec] ].
prolog:message(xref(no_mode(Term))) -->
    [ 'Invalid mode declaration in PlDoc comment: ~q'-[Term] ].
