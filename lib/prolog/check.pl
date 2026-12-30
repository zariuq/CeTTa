/* Checks of the loaded program: what its clauses call, what they say and what is declared. */
:- module(check, [check/0, list_undefined/0, list_undefined/1, list_trivial_fails/0,
                  list_trivial_fails/1, list_format_errors/0, list_format_errors/1, list_redefined/0,
                  list_void_declarations/0, list_autoload/0, list_cross_module_calls/0,
                  list_cross_module_calls/1, list_strings/0, list_strings/1, list_rationals/0,
                  list_rationals/1, list_confusable_identifiers/0, list_confusable_identifiers/1]).
:- autoload(library(apply), [foldl/4, partition/4]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(lists), [append/3, member/2, memberchk/2, reverse/2]).
:- autoload(library(option), [merge_options/3, option/2, option/3]).
:- autoload(library(pairs), [group_pairs_by_key/2, pairs_values/2]).
:- autoload(library(predicate_options), [check_predicate_options/0]).
:- autoload(library(prolog_clause), [clause_info/4, clause_name/2, predicate_name/2]).
:- autoload(library(prolog_codewalk), [prolog_program_clause/2, prolog_walk_code/1]).
:- use_module(library(prolog_format), []).
:- multifile checker/2, string_predicate/1, trivial_fail_goal/1, valid_string_goal/1,
             prolog:message//1.
:- dynamic checker/2, noted/2.

/* check/0 runs the goal of each clause of checker/2, whose second argument says what it looks for. */
check :-
    forall(checker(Goal, What),
           ( print_message(informational, check(pass(What))),
             forall(catch(Goal, Error, print_message(error, Error)), true) )).

checker(list_undefined, 'undefined predicates').
checker(list_trivial_fails, 'trivial failures').
checker(list_format_errors, 'format/2,3 and debug/3 templates').
checker(list_redefined, 'redefined system and global predicates').
checker(list_void_declarations, 'predicates with declarations but without clauses').
checker(list_autoload, 'predicates that need autoloading').
checker(check_predicate_options, 'predicate options lists').

/* ----- Calls ----- */

/* list_undefined(+Options): the predicates that are called and do not exist. The option of all these
 * predicates is module_class(Classes): the modules whose clauses are looked at, [user] if not given. */
list_undefined :- list_undefined([]).
list_undefined(Options0) :-
    scope(Options0, Options), calls([undefined(trace)], Options, Calls),
    findall(Name/Arity-Module-Place,
            ( member(call(Module:Goal, _, Place), Calls), functor(Goal, Name, Arity) ), Found0),
    findall((Module:Name/Arity)-Place, member(Name/Arity-Module-Place, Found0), Found),
    by_key(Found, Groups),
    ( Groups == [] -> true ; print_message(warning, check(undefined_procedures, Groups)) ).

/* list_trivial_fails(+Options): the calls that no clause can match. */
list_trivial_fails :- list_trivial_fails([]).
list_trivial_fails(Options0) :-
    scope(Options0, Options), calls([trace_reference(_), trace_condition(fails)], Options, Calls),
    findall(Key-(Goal-Place),
            ( member(call(Goal, _, Place), Calls), copy_term(Goal, Key), numbervars(Key, 0, _) ),
            Found),
    by_key(Found, Groups),
    (   Groups == [] -> true
    ;   print_message(warning, check(trivial_failures)),
        forall(member(_-Same, Groups),
               ( Same = [Goal-_|_], findall(Place, member(_-Place, Same), Places),
                 print_message(warning, check(trivial_failure(Goal, Places))) ))
    ).
fails(Goal, _) :-
    predicate_property(Goal, defined), \+ predicate_property(Goal, dynamic),
    \+ predicate_property(Goal, multifile), \+ predicate_property(Goal, foreign),
    \+ predicate_property(Goal, built_in), \+ accepted(Goal), given(Goal, Given),
    \+ clause(Given, _).
/* What the clauses see: the module comes with each argument that a declaration marks. */
given(Module:Goal, Module:Given) :-
    (   predicate_property(Module:Goal, meta_predicate(Declared))
    ->  Goal =.. [Name|Arguments], Declared =.. [_|Marks], qualified(Marks, Arguments, Module, Givens),
        Given =.. [Name|Givens]
    ;   Given = Goal
    ).
qualified([], [], _, []).
qualified([Mark|Marks], [Argument|Arguments], Module, [Given|Givens]) :-
    (   ( integer(Mark) ; memberchk(Mark, [:, ^, //]) ), \+ ( nonvar(Argument), Argument = _:_ )
    ->  Given = Module:Argument
    ;   Given = Argument
    ),
    qualified(Marks, Arguments, Module, Givens).
accepted(Goal) :- trivial_fail_goal(Goal), !.
accepted(Goal) :- home(Goal, Home), trivial_fail_goal(Home), !.

/* home(+Goal, -Home): with the module in which the predicate is defined. */
home(Module:Goal, Home) :-
    (   predicate_property(Module:Goal, imported_from(Module1)) -> Home = Module1:Goal
    ;   predicate_property(Module:Goal, built_in) -> Home = system:Goal
    ;   Home = Module:Goal
    ).

/* list_cross_module_calls(+Options): the calls Module:Goal of what Module keeps to itself. */
list_cross_module_calls :- list_cross_module_calls([]).
list_cross_module_calls(Options0) :-
    scope(Options0, Options), calls([trace_reference(_), trace_condition(private)], Options, Calls),
    (   Calls == [] -> true
    ;   print_message(warning, check(cross_module_calls)),
        forall(member(call(Goal, Caller, Place), Calls),
               print_message(warning, check(cross_module_call(Goal, Caller, Place))))
    ).
private(Module:Goal, Context) :-
    get_dict(module, Context, Module0), Module0 \== Module,
    \+ predicate_property(Module:Goal, built_in), \+ predicate_property(Module:Goal, public),
    \+ predicate_property(Module:Goal, multifile), functor(Goal, Name, Arity),
    \+ ( module_property(Module, exports(Exports)), memberchk(Name/Arity, Exports) ).

/* list_autoload/0: what the program calls and the library will supply at the first call. */
list_autoload :-
    scope([], Options), calls([trace_reference(_), trace_condition(supplied)], Options, Calls),
    findall(Module-(Name/Arity-File),
            ( member(call(Module:Goal, _, _), Calls), functor(Goal, Name, Arity),
              predicate_property(Module:Goal, autoload(File)) ),
            Found),
    by_key(Found, Groups),
    forall(member(Module-Files0, Groups),
           ( sort(Files0, Files), print_message(informational, check(autoload(Module, Files))) )).
supplied(Module:Goal, _) :-
    functor(Goal, Name, Arity), \+ current_predicate(Module:Name/Arity),
    catch(predicate_property(Module:Goal, autoload(_)), _, fail), !.

/* list_format_errors(+Options): the calls of format/2,3 and debug/3 whose arguments cannot be right. */
list_format_errors :- list_format_errors([]).
list_format_errors(Options0) :-
    scope(Options0, Options), calls([trace_reference(_), trace_condition(formats)], Options, Calls),
    forall(( member(call(Goal, _, Place), Calls), format_error(Goal, Error) ),
           ( home(Goal, Home), print_message(warning, check(Error, Home, Place)) )).
formats(Goal, _) :- once(format_error(Goal, _)).

format_error(Goal, Error) :-
    format_call(Goal, Format, Arguments), nonvar(Format), text_codes(Format, Codes),
    catch(prolog_format:argument_count(Codes, Needed), format_error(Reason), true),
    (   nonvar(Reason) -> Error = format_template(Reason)
    ;   var(Arguments) -> fail
    ;   is_list(Arguments)
    ->  length(Arguments, Given), Given =\= Needed, Error = format_argc(Needed, Given)
    ;   Arguments = [_|_] -> fail
    ;   Error = format_argv(Arguments)
    ;   Needed =\= 1, Error = format_argc(Needed, 1)
    ).
format_call(Module:format(Format, Arguments), Format, Arguments) :-
    predicate_property(Module:format(_, _), built_in).
format_call(Module:format(_, Format, Arguments), Format, Arguments) :-
    predicate_property(Module:format(_, _, _), built_in).
format_call(Module:debug(_, Format, Arguments), Format, Arguments) :-
    home(Module:debug(_, _, _), prolog_debug:_).
text_codes(Text, Codes) :- catch(text_to_string(Text, String), _, fail), string_codes(String, Codes).

/* ----- What is declared ----- */

/* list_void_declarations/0: the predicates with a declaration and without clauses. */
list_void_declarations :-
    findall(Module-(Name/Arity-Declared),
            ( own_predicate(Module, Goal), \+ predicate_property(Goal, number_of_clauses(_)),
              declaration(Declared), predicate_property(Goal, Declared),
              Goal = _:Head, functor(Head, Name, Arity) ),
            Found0),
    sort(Found0, Found),
    forall(member(Module-(Name/Arity-Declared), Found),
           ( functor(Head, Name, Arity),
             print_message(warning, check(void_declaration(Module:Head, Declared))) )).
declaration(discontiguous).
declaration(public).
declaration(volatile).
declaration(det).
declaration(meta_predicate(_)).

/* own_predicate(-Module, -Goal): what the modules of the program define, declare or export. */
own_predicate(Module, Module:Head) :-
    current_module(Module), module_property(Module, class(user)),
    (   current_predicate(Module:Name/Arity)
    ;   module_property(Module, exports(Exports)), member(Name/Arity, Exports)
    ),
    functor(Head, Name, Arity), \+ predicate_property(Module:Head, imported_from(_)).

/* list_redefined/0: what a module defines although it would see one of that name without. */
list_redefined :-
    findall(redefined(Module, From, Name/Arity),
            ( current_module(Module), module_property(Module, class(user)), Module \== user,
              redefined(Module, From, Name/Arity) ),
            Found0),
    sort(Found0, Found), forall(member(Item, Found), print_message(informational, check(Item))).
redefined(Module, From, Name/Arity) :-
    current_predicate(Module:Name/Arity), functor(Head, Name, Arity),
    \+ predicate_property(Module:Head, imported_from(_)),
    (   predicate_property(system:Head, built_in) -> From = system
    ;   current_predicate(user:Name/Arity), \+ predicate_property(user:Head, dynamic),
        \+ predicate_property(user:Head, imported_from(Module)), From = user
    ).

/* ----- Strings and rational numbers ----- */

/* list_strings(+Options): the strings of the clauses, but for the goals that take any text. */
list_strings :- list_strings([]).
list_strings(Options) :-
    constants(string, string_goal, Options, Found),
    forall(member(String-Place, Found),
           print_message(warning, check(string_in_clause(String, Place)))).

string_goal(Module:Goal) :- text_goal(Goal), predicate_property(Module:Goal, built_in), !.
string_goal(Goal) :- valid_string_goal(Goal), !.
string_goal(Goal) :- home(Goal, Home), valid_string_goal(Home), !.
string_goal(_:Goal) :- valid_string_goal(Goal), !.
text_goal(format(_)).
text_goal(format(_, _)).
text_goal(format(_, _, _)).
text_goal(string_codes(_, _)).
text_goal(string_code(_, _, _)).

/* list_rationals(+Options): the rational numbers of the clauses; those in arithmetic only if the option
 * arithmetic(true) is given. */
list_rationals :- list_rationals([]).
list_rationals(Options) :-
    ( option(arithmetic(true), Options) -> Without = no_goal ; Without = arithmetic_goal ),
    constants(rational_number, Without, Options, Found),
    forall(member(Number-Place, Found),
           print_message(warning, check(rational_in_clause(Number, Place)))).
rational_number(Term) :- rational(Term), \+ integer(Term).
no_goal(_) :- fail.
arithmetic_goal(Module:Goal) :-
    memberchk(Goal, [_ is _, _ =:= _, _ =\= _, _ < _, _ > _, _ =< _, _ >= _]),
    predicate_property(Module:Goal, built_in).

/* ----- Names that look alike ----- */

/* list_confusable_identifiers(+Options): names in the clauses that need no quotes and mix scripts, or
 * that look like another one. The tables for that (UTS #39) are not part of this library. They come
 * with library(unicode_security), if there is one: unicode_restriction_level/2 says how freely a name
 * mixes scripts, and unicode_skeleton/2 gives those that look alike the same skeleton. */
list_confusable_identifiers :- list_confusable_identifiers([]).
list_confusable_identifiers(Options0) :-
    scope(Options0, Options),
    (   exists_source(library(unicode_security))
    ->  use_module(library(unicode_security), []),
        findall(Name-clause(Reference),
                ( prolog_program_clause(Reference, Options), clause(Head, Body, Reference),
                  name_in(Head-Body, Name), plain_name(Name) ), Found0),
        sort(1, @<, Found0, Found),
        forall(( member(Name-Place, Found), unicode_security:unicode_restriction_level(Name, Level),
                 \+ memberchk(Level, [ascii_only, single_script]) ),
               print_message(warning, check(mixed_script_identifier(Name, Level, Place)))),
        findall(Skeleton-Named, ( member(Named, Found), Named = Name-_,
                                  unicode_security:unicode_skeleton(Name, Skeleton) ), Skeletons),
        by_key(Skeletons, Groups),
        forall(( member(Skeleton-Names, Groups), Names = [_,_|_] ),
               print_message(warning, check(confusable_identifier_collision(Skeleton, Names))))
    ;   print_message(warning, check(no_library(unicode_security)))
    ).
name_in(Term, Name) :- atom(Term), !, Name = Term.
name_in(Term, Name) :-
    compound(Term), ( compound_name_arity(Term, Name, _) ; arg(_, Term, Argument), name_in(Argument, Name) ).
plain_name(Name) :-
    atom(Name), sub_atom(Name, 0, 1, _, First), char_type(First, prolog_atom_start),
    format(atom(Shown), '~q', [Name]), Shown == Name.

/* constants(+Kind, +Without, +Options, -Found): the constants of a kind in the clauses, a pair
 * Constant-Place for each, in the order of the texts. */
constants(Kind, Without, Options0, Found) :-
    scope(Options0, Options),
    findall(Key-(Constant-Place),
            ( prolog_program_clause(Reference, Options),
              in_clause(Kind, Without, Reference, Constant, Place), key(Place, Key) ),
            Found0),
    keysort(Found0, Found1), pairs_values(Found1, Found).
in_clause(Kind, Without, Reference, Constant, Place) :-
    clause(Head0, Body, Reference), strip_module(Head0, Module, Head),
    \+ exempt(Kind, Module:Head),
    findall(Constant-Path, constant(Kind, Without, Module, Head, Body, Path, Constant), Constants),
    Constants \== [],
    ( catch(clause_info(Reference, File, Layout, _), _, fail) -> true ; true ),
    member(Constant-Path, Constants),
    (   nonvar(File), at_path(Path, Layout, Body, Exact) -> Place = file_term_position(File, Exact)
    ;   Place = clause(Reference)
    ).
exempt(string, Module:Head) :-
    functor(Head, Name, Arity), Arity2 is Arity-2,
    (   Indicator = Module:Name/Arity ; Indicator = Name/Arity
    ;   Arity >= 2, ( Indicator = Module:Name//Arity2 ; Indicator = Name//Arity2 )
    ),
    string_predicate(Indicator), !.

/* constant(...): on backtracking each constant with the way to it, the numbers of the arguments. */
constant(Kind, _, _, Head, _, [1|Path], Constant) :- in_term(Head, Kind, Path, Constant).
constant(Kind, Without, Module, _, Body, [2|Path], Constant) :-
    in_body(Body, Module, Kind, Without, Path, Constant).
in_body(Body, _, _, _, _, _) :- var(Body), !, fail.
in_body(Module:Body, _, Kind, Without, [2|Path], Constant) :- atom(Module), !,
    in_body(Body, Module, Kind, Without, Path, Constant).
in_body(Body, Module, Kind, Without, [I|Path], Constant) :- control(Body), !,
    arg(I, Body, Goal), in_body(Goal, Module, Kind, Without, Path, Constant).
in_body(Goal, Module, Kind, Without, Path, Constant) :-
    \+ ( callable(Goal), call(Without, Module:Goal) ), in_term(Goal, Kind, Path, Constant).
control((_, _)).
control((_ ; _)).
control((_ -> _)).
control((_ *-> _)).
control(\+ _).
in_term(Term, Kind, Path, Constant) :-
    (   compound(Term)
    ->  Path = [I|Path1], arg(I, Term, Argument), in_term(Argument, Kind, Path1, Constant)
    ;   call(Kind, Term), Path = [], Constant = Term
    ).

/* at_path(+Path, +Layout, +Body, -Place): the place of what is reached by the numbers. The layout of a
 * fact is that of its head. */
at_path([1|Path], Layout, true, Place) :- down(Path, Layout, Place), !.
at_path(Path, Layout, _, Place) :- down(Path, Layout, Place).
down(_, Layout, _) :- var(Layout), !, fail.
down(Path, parentheses_term_position(_, _, Layout), Place) :- !, down(Path, Layout, Place).
down([], Layout, Layout) :- !.
down([I|Path], term_position(_, _, _, _, Layouts), Place) :- !,
    nth_layout(I, Layouts, Layout), down(Path, Layout, Place).
down([1|Path], brace_term_position(_, _, Layout), Place) :- !, down(Path, Layout, Place).
down([I|Path], list_position(From, To, [Layout|Layouts], Tail), Place) :-
    (   I =:= 1 -> down(Path, Layout, Place)
    ;   Layouts == [] -> Tail \== none, down(Path, Tail, Place)
    ;   down(Path, list_position(From, To, Layouts, Tail), Place)
    ).
nth_layout(I, [Layout|Layouts], Found) :-
    ( I =:= 1 -> Found = Layout ; I1 is I-1, nth_layout(I1, Layouts, Found) ).

/* ----- The walk ----- */

scope(Options0, Options) :-
    merge_options(Options0, [module_class([user])], Options), option(module_class(Classes), Options),
    must_be(list(oneof([user, system, library, test, development])), Classes).

/* calls(+Which, +Options, -Calls): call(Callee, Caller, Place) for each call that the options Which
 * select, in the order of the texts. The places are looked up only for the clauses that have some. */
calls(Which, Options, Calls) :-
    append(Which, Options, Options1), walked([source(false)|Options1], Calls1),
    findall(Reference, member(call(_, _, clause(Reference)), Calls1), References0),
    sort(References0, References),
    findall(Call, ( member(Call, Calls1), \+ Call = call(_, _, clause(_)) ), Others),
    (   References == [] -> Calls2 = Others
    ;   walked([clauses(References)|Options1], Calls3), append(Calls3, Others, Calls2)
    ),
    findall(Key-Call, ( member(Call, Calls2), arg(3, Call, Place), key(Place, Key) ), Pairs0),
    keysort(Pairs0, Pairs), pairs_values(Pairs, Calls).
walked(Options, Calls) :-
    flag('$check_walk', Id, Id+1),
    call_cleanup(( prolog_walk_code([on_trace(note(Id))|Options]),
                   findall(Call, noted(Id, Call), Calls) ),
                 retractall(noted(Id, _))).
note(Id, Callee, Caller, Place) :- assertz(noted(Id, call(Callee, Caller, Place))).

by_key(Pairs0, Groups) :- keysort(Pairs0, Pairs), group_pairs_by_key(Pairs, Groups).

/* key(+Place, -Key): places are put in the order of files and of what stands in them. */
key(Place, Key) :-
    (   where(Place, File, Line, Column)
    ->  ( Column = none -> C = -1 ; C = Column ), Key = place(File, Line, C)
    ;   Place = clause(Reference) -> Key = reference(Reference)
    ;   Key = other(Place)
    ).
where(clause_term_position(Reference, Position), File, Line, Column) :-
    clause_property(Reference, file(File0)), !,
    (   exact(File0, Position, Line, Column) -> File = File0
    ;   where(clause(Reference), File, Line, Column)
    ).
where(clause(Reference), File, Line, none) :-
    clause_property(Reference, file(File)), clause_property(Reference, line_count(Line)).
where(file_term_position(File, Position), File, Line, Column) :- exact(File, Position, Line, Column).
where(file(File, Line, _, _), File, Line, none).
exact(File, Position, Line, Column) :-
    ( Position = From-To -> true ; compound(Position), arg(1, Position, From), arg(2, Position, To) ),
    To > From, prolog_codewalk:line_of(File, From, Line, Column).

/* ----- Messages ----- */

prolog:message(check(Message)) --> check:message(Message).
prolog:message(check(undefined_procedures, Groups)) -->
    [ 'The predicates below are not defined. If these are defined', nl,
      'at runtime using assert/1, use :- dynamic Name/Arity.', nl, nl ], check:undefined(Groups).
prolog:message(check(Error, Goal, Place)) -->
    { Goal = _:Head, functor(Head, Name, Arity), format(string(Indicator), '~w', [Name/Arity]) },
    check:place(Place), [ nl, '    '-[], ansi(code, '~w', [Indicator]), ': '-[] ], check:error(Error).

message(pass(What)) --> [ 'Checking ~w ...'-[What] ].
message(trivial_failures) --> [ 'The following goals fail because there are no matching clauses.' ].
message(trivial_failure(Goal0, Places)) -->
    { ( Goal0 = user:Goal -> true ; Goal = Goal0 ) },
    [ '~p'-[Goal], ', which is called from'-[], nl ], places(Places).
message(cross_module_calls) --> [ 'Qualified calls to private predicates'-[] ].
message(cross_module_call(Module:Goal, _, Place)) -->
    { functor(Goal, Name, Arity) }, [ '  '-[] ], place(Place),
    [ 'Cross-module call to ~p'-[Module:Name/Arity] ].
message(void_declaration(Module:Goal, Declared)) -->
    { predicate_name(Module:Goal, Name) },
    [ ansi(code, '~w', [Name]), ' is declared with ', ansi(code, '~p', [Declared]),
      ' but has no clauses' ].
message(redefined(Module, From, Indicator)) -->
    { format(string(Name), '~w', [Module:Indicator]),
      ( From == system -> What = system ; What = global ) },
    [ ansi(code, '~w', [Name]), '~t~30| Redefined ~w predicate'-[What] ].
message(autoload(Module, Files)) -->
    [ 'Loaded into module ~q when they are called:'-[Module] ], files(Files).
message(string_in_clause(String, Place)) --> place(Place), [ 'String ~q'-[String] ].
message(rational_in_clause(Number, Place)) --> place(Place), [ 'Rational ~q'-[Number] ].
message(mixed_script_identifier(Name, Level, Place)) -->
    place(Place), [ 'Mixed-script identifier ~w (~w)'-[Name, Level] ].
message(confusable_identifier_collision(Skeleton, Names)) -->
    [ 'Distinct identifiers with the same UTS #39 skeleton ~w:'-[Skeleton] ], names_at(Names).
message(no_library(Name)) -->
    [ 'library(~w) is not installed, so names are not compared by their look'-[Name] ].

error(format_argc(Needed, Given)) --> [ 'Template requires ~w arguments, got ~w'-[Needed, Given] ].
error(format_argv(Arguments)) --> [ 'Arguments are not in a list (deprecated): ~p'-[Arguments] ].
error(format_template(Reason)) -->
    {   Reason = format(Text) -> true
    ;   Reason = existence_error(What, Name),
        format(string(Text), '~w `~q\' does not exist', [What, Name])
    },
    [ 'Invalid template: ~w'-[Text] ].

undefined([]) --> [].
undefined([(Module:Name/Arity)-Places|Groups]) -->
    { functor(Head, Name, Arity), predicate_name(Module:Head, Text) },
    [ ansi(code, '~w', [Text]), ', which is referenced by', nl ], places(Places), undefined(Groups).
files([]) --> [].
files([Indicator-File|Files]) --> [ nl, '    ~q from ~w'-[Indicator, File] ], files(Files).

names_at([]) --> [].
names_at([Name-Place|Names]) --> [ nl, '    ' ], place(Place), [ '~w'-[Name] ], names_at(Names).
places([]) --> [].
places([Place|Places]) -->
    { called_by(Place, Text) }, [ '\t' ], place(Place), [ '~w'-[Text], nl ], places(Places).
called_by(clause_term_position(Reference, _), Text) :- !, clause_name(Reference, Text).
called_by(clause(Reference), Text) :- !, clause_name(Reference, Text).
called_by(_, '(initialization)').
place(Place) -->
    (   { where(Place, File, Line, Column) }
    ->  ( { Column == none } -> [ url(File:Line), ': ' ] ; [ url(File:Line:Column), ': ' ] )
    ;   []
    ).
