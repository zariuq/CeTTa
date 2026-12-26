/* The calls that the clauses of a program make. */
:- module(prolog_codewalk, [prolog_walk_code/1, prolog_program_clause/2]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(lists), [member/2, memberchk/2, same_length/2]).
:- autoload(library(option), [option/2, option/3]).
:- autoload(library(prolog_clause), [clause_info/4, initialization_layout/4]).
:- use_module(library(prolog_metainference), []).
:- autoload(library(readutil), [read_file_to_codes/3]).
:- meta_predicate prolog_walk_code(:).
:- multifile prolog:message//1.

/* prolog_walk_code(+Options) looks at each call in the bodies of the clauses, and in the goals that
 * they hand to others.
 *
 *   module(Module), module_class(Classes), clauses(References)   which clauses
 *   trace_reference(Goal), trace_condition(Condition)            which calls are reported
 *   on_edge(Report), on_trace(Report)                            to whom; else a message is printed
 *   undefined(error), undefined(trace)                           report an unresolved call
 *   walk_meta_predicates(Boolean), infer_meta_predicates(Which)  goals that are arguments
 *   source(Boolean)                                              whether the exact places are wanted */
prolog_walk_code(Module:Options) :-
    walk(Options, Module, Walk), prolog_metainference:start,
    (   option(clauses(References), Options)
    ->  forall(( member(Reference, References), clause(Head, Body, Reference), Body \== true ),
               in_clause(Reference, Head, Body, Walk))
    ;   forall(( prolog_program_clause(Reference, Options), clause(Head, Body, Reference),
                 Body \== true ),
               in_clause(Reference, Head, Body, Walk)),
        forall(( '$init_goal'(_, Goal, Where), wanted_module(Goal, Options) ),
               in_initialization(Goal, Where, Walk))
    ).

/* prolog_program_clause(-Reference, +Options): the clauses of the program, or of a part of it. */
prolog_program_clause(Reference, Options) :-
    wanted_module(Module, Options), current_predicate(Module:Name/Arity), functor(Head, Name, Arity),
    \+ predicate_property(Module:Head, imported_from(_)),
    \+ predicate_property(Module:Head, foreign), nth_clause(Module:Head, _, Reference).
wanted_module(Goal, Options) :- nonvar(Goal), Goal = Module0:_, !, wanted_module(Module0, Options).
wanted_module(Module, Options) :-
    option(module(Module0), Options), nonvar(Module0), !, Module = Module0.
wanted_module(Module, Options) :-
    option(module(Module), Options, _), option(module_class(Classes), Options, [user, library]),
    current_module(Module), module_property(Module, class(Class)), memberchk(Class, Classes).

/* walk(Goal, Condition, Report, Undefined, Meta, Infer, Source): the options that the walk needs. */
walk(Options, Module, walk(Goal, Condition, Report, Undefined, Meta, Infer, Source)) :-
    ( option(trace_reference(Goal0), Options) -> Goal = some(Goal0) ; Goal = none ),
    (   option(trace_condition(Condition0), Options) -> Condition = Module:Condition0
    ;   Condition = true
    ),
    (   option(on_edge(Report0), Options) -> Report = edge(Module:Report0)
    ;   option(on_trace(Report0), Options) -> Report = trace(Module:Report0)
    ;   Report = message
    ),
    option(undefined(Undefined), Options, ignore), must_be(oneof([ignore, error, trace]), Undefined),
    option(walk_meta_predicates(Meta), Options, true),
    option(infer_meta_predicates(Infer), Options, true), option(source(Source), Options, true).

in_clause(Reference, Head0, Body0, Walk) :-
    strip_module(Head0, Module, Head),
    ( arg(7, Walk, true), catch(clause_info(Reference, _, Layout, _), _, fail) -> true ; true ),
    ( parts(Layout, [_, Place]) -> true ; true ),
    ( clause_property(Reference, module(Text)) -> true ; Text = Module ),
    in_goal(Body0, Module, Place, from(Module:Head, clause(Reference), Text), Walk).

in_initialization(Goal0, Where, Walk) :-
    strip_module(Goal0, Module, Goal),
    (   arg(7, Walk, true), catch(initialization_layout(Where, Module:Goal, _, Place), _, fail)
    ->  true
    ;   true
    ),
    in_goal(Goal, Module, Place, from('<initialization>', initialization(Where), Module), Walk).

/* ----- Goals ----- */

in_goal(Goal, _, _, _, _) :- var(Goal), !.
in_goal(Module:Goal, _, Place, From, Walk) :- !,
    (   atom(Module)
    ->  ( parts(Place, [_, Place1]) -> true ; true ), in_goal(Goal, Module, Place1, From, Walk)
    ;   true
    ).
in_goal(Goal, Module, Place, From, Walk) :- control(Goal, A, B), !,
    ( parts(Place, [PlaceA, PlaceB]) -> true ; true ),
    in_goal(A, Module, PlaceA, From, Walk), in_goal(B, Module, PlaceB, From, Walk).
in_goal(\+ Goal, Module, Place, From, Walk) :- !,
    ( parts(Place, [Place1]) -> true ; true ), in_goal(Goal, Module, Place1, From, Walk).
in_goal(Goal, Module, Place, From, Walk) :- callable(Goal), !,
    call_of(Module:Goal, Place, From, Walk),
    (   arg(5, Walk, false) -> true
    ;   inner_goal(Goal, Inner)
    ->  ( parts(Place, [_, Place1]) -> true ; true ), in_goal(Inner, Module, Place1, From, Walk)
    ;   marks_of(Module:Goal, Walk, Specification)
    ->  Goal =.. [_|Arguments], Specification =.. [_|Marks],
        ( parts(Place, Places), same_length(Places, Marks) -> true ; same_length(Places, Marks) ),
        in_arguments(Arguments, Marks, Places, Module, From, Walk)
    ;   true
    ).
in_goal(_, _, _, _, _).

control((A, B), A, B).
control((A ; B), A, B).
control((A -> B), A, B).
control((A *-> B), A, B).

in_arguments([], [], _, _, _, _).
in_arguments([Argument|Arguments], [Mark|Marks], [Place|Places], Module, From, Walk) :-
    (   var(Argument) -> true
    ;   Mark == (//) -> in_grammar(Argument, Module, Place, From, Walk)
    ;   Mark == (^) -> in_quantified(Argument, Module, Place, From, Walk)
    ;   integer(Mark), prolog_metainference:called_with(Mark, Argument, Goal)
    ->  in_goal(Goal, Module, Place, From, Walk)
    ;   true
    ),
    in_arguments(Arguments, Marks, Places, Module, From, Walk).

in_quantified(Goal, Module, Place, From, Walk) :-
    (   nonvar(Goal), Goal = _^Goal1
    ->  ( parts(Place, [_, Place1]) -> true ; true ), in_quantified(Goal1, Module, Place1, From, Walk)
    ;   in_goal(Goal, Module, Place, From, Walk)
    ).

/* The body of a grammar rule: what it calls gets two arguments more. */
in_grammar(Body, _, _, _, _) :- var(Body), !.
in_grammar(Module:Body, _, Place, From, Walk) :- atom(Module), !,
    ( parts(Place, [_, Place1]) -> true ; true ), in_grammar(Body, Module, Place1, From, Walk).
in_grammar(Body, Module, Place, From, Walk) :- ( control(Body, A, B) ; Body = (A | B) ), !,
    ( parts(Place, [PlaceA, PlaceB]) -> true ; true ),
    in_grammar(A, Module, PlaceA, From, Walk), in_grammar(B, Module, PlaceB, From, Walk).
in_grammar(\+ Body, Module, Place, From, Walk) :- !,
    ( parts(Place, [Place1]) -> true ; true ), in_grammar(Body, Module, Place1, From, Walk).
in_grammar({Goal}, Module, Place, From, Walk) :- !,
    ( parts(Place, [Place1]) -> true ; true ), in_goal(Goal, Module, Place1, From, Walk).
in_grammar(Body, _, _, _, _) :- ( Body == ! ; Body == [] ; Body = [_|_] ; string(Body) ), !.
in_grammar(Body, Module, Place, From, Walk) :-
    (   prolog_metainference:called_with(2, Body, Goal) -> in_goal(Goal, Module, Place, From, Walk)
    ;   true
    ).

/* The body of a lambda expression, with its parameters in place. */
inner_goal(Lambda, Goal) :-
    Lambda =.. [>>, Parameters0, Body0|Arguments], nonvar(Body0),
    ( nonvar(Parameters0), Parameters0 = Free/List0 -> true ; Free = [], List0 = Parameters0 ),
    copy_term(Free/List0>>Body0, Free/List>>Body), given(List, Arguments, More),
    prolog_metainference:extended(Body, More, Goal).
given(List, [Argument|Arguments], More) :-
    nonvar(List), List = [Argument|Rest], !, given(Rest, Arguments, More).
given(_, More, More).

marks_of(Goal, _, Specification) :- predicate_property(Goal, meta_predicate(Specification)), !.
marks_of(Goal, Walk, Specification) :-
    \+ arg(6, Walk, false), prolog_metainference:inferred_for(Goal, Specification).

/* ----- What is said of a call ----- */

/* from(Caller, Origin, Module): whose text the call is in. */
call_of(Goal, Place, From, Walk) :-
    arg(4, Walk, Undefined),
    (   Undefined == ignore -> true
    ;   exists(Goal) -> true
    ;   Undefined == trace -> arg(3, Walk, Reporter), report(Reporter, Goal, Place, From, Walk)
    ;   unknown(Goal, Place, From)
    ),
    arg(1, Walk, Wanted),
    (   Wanted = some(Pattern), meant(Goal, Pattern, Callee), condition(Walk, Callee, From)
    ->  arg(3, Walk, Report), report(Report, Callee, Place, From, Walk)
    ;   true
    ).

/* A pattern can name the module of the text or that of the definition. */
meant(Goal, Pattern, Goal) :- subsumes_term(Pattern, Goal), !.
meant(Module:Goal, Pattern, Home:Goal) :-
    (   predicate_property(Module:Goal, imported_from(Home0)) -> Home = Home0
    ;   built_in(Module:Goal), Home = system
    ),
    subsumes_term(Pattern, Home:Goal).
built_in(Goal) :- predicate_property(Goal, system), !.

exists(Goal) :- predicate_property(Goal, defined), !.
exists(Goal) :- predicate_property(Goal, dynamic), !.
exists(Goal) :- catch(predicate_property(Goal, autoload(_)), _, fail), !.

condition(Walk, Callee, from(Caller, Origin, Module)) :-
    arg(2, Walk, Condition),
    (   Condition == true -> true
    ;   ( Origin = clause(Reference) -> Pair = clause-Reference
        ; Origin = initialization(Where), Pair = (initialization)-Where ),
        dict_pairs(Context, _, [caller-Caller, module-Module, Pair]), call(Condition, Callee, Context)
    ).

report(edge(Report), Callee, Place, From, Walk) :- !,
    From = from(Caller, Origin, _), arg(7, Walk, Source), location(Origin, Place, Source, Location),
    ( call(Report, Callee, Caller, Location) -> true ; true ).
report(trace(Report), Callee, Place, From, _) :- !,
    From = from(Caller, Origin, _), raw_location(Origin, Place, Location),
    ( call(Report, Callee, Caller, Location) -> true ; true ).
report(message, Callee, Place, From, Walk) :-
    From = from(Caller, Origin, _), arg(7, Walk, Source), location(Origin, Place, Source, Location),
    print_message(informational, codewalk(call(Callee, Caller, Location))).
unknown(Goal, Place, from(Caller, Origin, _)) :-
    location(Origin, Place, true, Location),
    print_message(error, codewalk(undefined(Goal, Caller, Location))).

raw_location(clause(Reference), Place, Location) :-
    (   nonvar(Place) -> Location = clause_term_position(Reference, Place)
    ;   Location = clause(Reference)
    ).
raw_location(initialization(File:Line), Place, Location) :-
    (   nonvar(Place) -> Location = file_term_position(File, Place)
    ;   Location = file(File, Line, -1, _)
    ).

/* location(+Origin, +Place, +Exact, -Location): a dict with what is known. */
location(Origin, Place, Exact, Location) :-
    (   Origin = clause(Reference)
    ->  Pairs0 = [clause-Reference|Pairs1],
        (   clause_property(Reference, file(File)), clause_property(Reference, line_count(Line)) -> true
        ;   true
        )
    ;   Origin = initialization(File:Line), Pairs0 = Pairs1
    ),
    (   var(File) -> Pairs1 = []
    ;   Exact \== false, begins(Place, From), line_of(File, From, Line1, Column)
    ->  Pairs1 = [file-File, character_count-From, line_count-Line1, line_position-Column]
    ;   Pairs1 = [file-File, line_count-Line]
    ),
    dict_pairs(Location, _, Pairs0).
begins(Place, From) :-
    compound(Place), arg(1, Place, From), integer(From), arg(2, Place, To), To > From.

/* line_of(+File, +Offset, -Line, -Column): the lines of the last file are kept. */
line_of(File, Offset, Line, Column) :-
    (   nb_current('$codewalk_lines', lines(File, Starts)) -> true
    ;   catch(read_file_to_codes(File, Codes, []), _, fail), starts(Codes, 0, List),
        Starts =.. [starts, 0|List], nb_setval('$codewalk_lines', lines(File, Starts))
    ),
    functor(Starts, _, Number), line_in(1, Number, Starts, Offset, Line), arg(Line, Starts, Start),
    Column is Offset-Start.
starts([], _, []).
starts([Code|Codes], I, Starts) :-
    I1 is I+1, ( Code =:= 0'\n -> Starts = [I1|Starts1] ; Starts = Starts1 ),
    starts(Codes, I1, Starts1).
line_in(Low, High, Starts, Offset, Line) :-
    (   Low >= High -> Line = Low
    ;   Middle is (Low+High+1)//2, arg(Middle, Starts, Start),
        ( Start =< Offset -> line_in(Middle, High, Starts, Offset, Line)
        ; High1 is Middle-1, line_in(Low, High1, Starts, Offset, Line) )
    ).

/* parts(+Layout, -Places) of the arguments */
parts(Layout, _) :- var(Layout), !, fail.
parts(term_position(_, _, _, _, Places), Places).
parts(brace_term_position(_, _, Place), [Place]).
parts(parentheses_term_position(_, _, Layout), Places) :- parts(Layout, Places).

prolog:message(codewalk(undefined(Module:Goal, _, Location))) -->
    { functor(Goal, Name, Arity) }, prolog_codewalk:where(Location),
    ( { Module == user } -> [ 'Unknown procedure: ~q'-[Name/Arity] ]
    ; [ 'Unknown procedure: ~q'-[Module:Name/Arity] ] ).
prolog:message(codewalk(call(Callee, Caller, Location))) -->
    prolog_codewalk:where(Location), [ '~p called from ~p'-[Callee, Caller] ].
where(Location) -->
    (   { get_dict(file, Location, File), get_dict(line_count, Location, Line) }
    ->  ( { get_dict(line_position, Location, Column) } -> [ '~w:~w:~w: '-[File, Line, Column] ]
        ; [ '~w:~w: '-[File, Line] ] )
    ;   []
    ).
