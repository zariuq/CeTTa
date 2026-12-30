:- module(plunit,
          [ set_test_options/1,
            begin_tests/1,
            begin_tests/2,
            end_tests/1,
            run_tests/0,
            run_tests/1,
            run_tests/2,
            load_test_files/1,
            running_tests/0,
            current_test/5,
            current_test_unit/2,
            test_report/1
          ]).
:- autoload(library(aggregate), [aggregate_all/3]).
:- autoload(library(error), [domain_error/2, existence_error/2, instantiation_error/1, must_be/2]).
:- autoload(library(lists), [append/3, member/2]).
:- autoload(library(option), [option/2]).
:- autoload(library(ordsets), [ord_memberchk/2]).

/* Unit tests. The clauses between begin_tests/1,2 and end_tests/1 go to a
 * module of their own, plunit_NAME, that sees the module around it. A clause of
 * test/1 or test/2 becomes two: a fact 'unit test'/4 that says what is expected,
 * and a clause of 'unit body'/2, so that the body is compiled as any other. The
 * term vars(...) holds the variables that both share. As the two belong to the
 * file, loading the file again replaces them. */

:- meta_predicate
    attempt(0, -),
    answered(0, +, -),
    captured(0, -),
    deterministic(0, -),
    limited(0, +),
    timed(0, -),
    with_flags(+, 0).

:- multifile
    prolog:message//1,
    prolog:error_message//1,
    prolog:assertion_failed/2,
    prolog:make_hook/2,
    system:term_expansion/2.

:- dynamic
    unit/5,             % unit(Unit, Module, Context, File, Options)
    open_unit/5,        % open_unit(Unit, Module, Source, Stream, Context), innermost first
    on_line/3,          % on_line(File:Line, Name, Number of tests so far), of one line
    running/3,          % running(Unit:Name, File:Line, Number/Total), innermost first
    fixme/5,            % fixme(Unit, Name, Line, Reason, How), of the last run
    system:term_expansion/2.


                 /*******************************
                 *           SETTINGS           *
                 *******************************/

/* Every setting is a flag plunit_NAME. Those of run_setting/3 can also be given
 * for one run. */
setting(load(Value), Value, oneof([never, always, normal])).
setting(run(Value), Value, oneof([manual, make, make(all)])).
setting(Setting, Value, Type) :- run_setting(Setting, Value, Type).

run_setting(silent(Value), Value, boolean).
run_setting(format(Value), Value, oneof([tty, log])).
run_setting(output(Value), Value, oneof([always, on_failure])).
run_setting(show_blocked(Value), Value, boolean).
run_setting(occurs_check(Value), Value, oneof([false, true, error])).
run_setting(cleanup(Value), Value, boolean).
run_setting(jobs(Value), Value, positive_integer).
run_setting(timeout(Value), Value, number).

default(plunit_load, normal, atom).
default(plunit_run, make, term).
default(plunit_silent, false, boolean).
default(plunit_format, tty, atom).
default(plunit_output, on_failure, atom).
default(plunit_show_blocked, false, boolean).
default(plunit_cleanup, true, boolean).
default(plunit_jobs, 1, integer).
default(plunit_timeout, 3600.0, float).

:- forall(default(Flag, Value, Type),
          create_prolog_flag(Flag, Value, [type(Type), keep(true)])).

set_test_options(Options) :-
    (   nonvar(Options), Options = [Option|Rest]
    ->  set_test_option(Option),
        set_test_options(Rest)
    ;   Options == [] -> true
    ;   set_test_option(Options)
    ).

set_test_option(Option) :-
    (   var(Option) -> domain_error(option, Option)
    ;   Option == sto(true) -> print_message(warning, plunit(Option))
    ;   setting(Option, Value, Type)
    ->  must_be(Type, Value),
        flag_of(Option, Flag, New),
        set_flag(Flag, New)
    ;   domain_error(option, Option)
    ).

flag_of(Setting, Flag, Value) :-
    Setting =.. [Name, Value0],
    atom_concat(plunit_, Name, Flag),
    (   Name == timeout -> Value is float(Value0) ; Value = Value0   ).

set_flag(Flag, Value) :-
    (   current_prolog_flag(Flag, _) -> set_prolog_flag(Flag, Value)
    ;   create_prolog_flag(Flag, Value, [type(atom)])
    ).

/* The options of one run hold until it ends, of several for one setting the
 * last. */
run_flags(Options, Flags) :-
    findall(Flag-New,
            (   member(Option, Options),
                (   var(Option) -> instantiation_error(Option) ; true   ),
                run_setting(Option, Value, Type),
                must_be(Type, Value),
                flag_of(Option, Flag, New)
            ),
            Flags).

with_flags(Flags, Goal) :-
    findall(Flag-Old,
            (   member(Flag-_, Flags),
                (   current_prolog_flag(Flag, Old0) -> Old = Old0 ; Old = false   )
            ),
            Before),
    setup_call_cleanup(set_flags(Flags), Goal, set_flags(Before)).

set_flags(Flags) :- forall(member(Flag-Value, Flags), set_flag(Flag, Value)).


                 /*******************************
                 *            LOADING           *
                 *******************************/

begin_tests(Unit) :- begin_tests(Unit, []).

begin_tests(Unit, Options0) :-
    must_be(atom, Unit),
    unit_options(Options0, Options),
    source_location(_, _),
    prolog_load_context(source, Source),
    prolog_load_context(stream, Stream),
    '$set_source_module'(Context, Context),
    (   tests_are_loaded
    ->  atom_concat(plunit_, Unit, Module),
        unit_module(Unit, Module, Context, Source, Options)
    ;   Module = []
    ),
    forget_ended_units,
    retractall(on_line(_, _, _)),
    asserta(open_unit(Unit, Module, Source, Stream, Context)),
    (   clause(system:term_expansion(_, _), plunit:unit_term(_, _)) -> true
    ;   assertz((system:term_expansion(Term, Clauses) :- plunit:unit_term(Term, Clauses)))
    ),
    (   Module == [] -> true ; '$set_source_module'(_, Module)   ).

tests_are_loaded :-
    current_prolog_flag(plunit_load, Load),
    (   Load == normal -> \+ current_prolog_flag(optimise, true) ; Load == always   ).

unit_module(Unit, Module, Context, File, Options) :-
    (   unit(Unit, Module, _, Other, _), Other \== File, source_file(Other)
    ->  format(atom(Loaded), 'Already loaded from ~w', [Other]),
        throw(error(permission_error(redefine, module, Module), context(system:module/2, Loaded)))
    ;   true
    ),
    set_module(Module:base(Context)),
    set_module(Module:class(test)),
    discontiguous(Module:('unit test'/4, 'unit body'/2)),
    (   unit(Unit, Module, Context, File, Known), Known =@= Options -> true
    ;   transaction(( retractall(unit(Unit, _, _, _, _)),
                      assertz(unit(Unit, Module, Context, File, Options)) ))
    ).

end_tests(Unit) :-
    forget_ended_units,
    (   open_unit(Open, Module, _, _, Context) -> true ; Open = (-)   ),
    (   Unit == Open, nonvar(Module) -> true
    ;   throw(error(context_error(plunit_close(Unit, Open)), _))
    ),
    once(retract(open_unit(Unit, Module, _, _, Context))),
    (   Module == [] -> true ; '$set_source_module'(_, Context)   ),
    no_hook_without_unit.

/* The hook that rewrites the clauses is there only while a unit is open, as
 * otherwise every sentence of every file would have to pass through it. A text
 * that ends inside a unit, or whose loading is broken off there, closes it. */
forget_ended_units :-
    forall(( clause(open_unit(_, _, _, Stream, _), true, Ref), \+ is_stream(Stream) ), erase(Ref)),
    no_hook_without_unit.

no_hook_without_unit :-
    (   open_unit(_, _, _, _, _) -> true
    ;   forall(clause(system:term_expansion(_, _), plunit:unit_term(_, _), Ref), erase(Ref))
    ).

/* Text that a unit includes is part of it, a file that it loads is not. */
unit_term(Term, Clauses) :-
    prolog_load_context(source, Source),
    open_unit(_, Module, Source0, _, _),
    !,
    Source == Source0,
    (   Term == end_of_file
    ->  prolog_load_context(stream, Stream),
        retractall(open_unit(_, _, Source, Stream, _)),
        no_hook_without_unit,
        fail
    ;   ( Module == [] ; \+ tests_are_loaded )
    ->  skipped(Term), Clauses = []
    ;   '$set_source_module'(Current, Current),
        Current == Module,
        test_clauses(Term, Module, Clauses)
    ).

/* With the option load(never) the text of a unit is passed over. */
skipped(Term) :-
    \+ (   nonvar(Term),
           Term = (:- Directive),
           nonvar(Directive),
           ( Directive = begin_tests(_) ; Directive = begin_tests(_, _) ; Directive = end_tests(_) )
       ).

test_clauses(Clause, Module, Clauses) :-
    nonvar(Clause),
    (   Clause = (Head :- _) -> true ; Head = Clause   ),
    nonvar(Head),
    (   Head = test(Name), Options = [] ; Head = test(Name, Options)   ),
    !,
    catch(translated(Clause, Name, Options, Module, Clauses),
          error(Formal, Context),
          ( print_message(error, error(Formal, Context)), Clauses = [] )).

translated(Clause, Name, Options0, Module, Clauses) :-
    (   Clause = (_ :- Body) -> true ; existence_error(body, test(Name))   ),
    source_location(File, Line),
    (   prolog_load_context(variable_names, Names) -> true ; Names = []   ),
    test_options(Options0, Names, Options),
    body_name(Name, File, Line, Id),
    term_variables(Options0, OfOptions),
    term_variables(Body, OfBody0),
    sort(OfBody0, OfBody),
    shared(OfOptions, OfBody, Shared),
    Variables =.. [vars|Shared],
    Clauses = [ 'unit test'(Name, Line, Options, Module:'unit body'(Id, Variables)),
                ( 'unit body'(Id, Variables) :- Body )
              ].

/* Several tests of one name can stand on one line, above all if a rewritten
 * sentence has given them. */
body_name(Name, File, Line, Id) :-
    atomic_list_concat([Name, '@line ', Line], First),
    (   on_line(File:Line, _, _) -> true ; retractall(on_line(_, _, _))   ),
    (   retract(on_line(File:Line, Name, N0)) -> true ; N0 = 0   ),
    N is N0+1,
    assertz(on_line(File:Line, Name, N)),
    (   N =:= 1 -> Id = First ; atomic_list_concat([First, ' (', N, ')'], Id)   ).

shared([], _, []).
shared([V|Variables], OfBody, Shared) :-
    (   ord_memberchk(V, OfBody) -> Shared = [V|Shared1] ; Shared = Shared1   ),
    shared(Variables, OfBody, Shared1).


                 /*******************************
                 *            OPTIONS           *
                 *******************************/

unit_options(Options0, Options) :-
    must_be(list, Options0),
    checked_options(Options0, unit_option, [], First, _, Rest),
    append(First, Rest, Options).

/* What a test should give comes first in the list if it is the usual success,
 * with everything that has to hold then: true(Checks). */
test_options(Options0, Names, Options) :-
    (   var(Options0) -> instantiation_error(Options0)
    ;   is_list(Options0) -> List = Options0
    ;   List = [Options0]
    ),
    checked_options(List, test_option, Names, First, Checks, Rest),
    append(First, Rest, Others),
    findall(Option, ( member(Option, Others), result(Option) ), Results0),
    (   Checks = [_|_] -> Options = [true(Checks)|Others], Results = [true(Checks)|Results0]
    ;   Results0 == [] -> Options = [true([true])|Others], Results = []
    ;   Options = Others, Results = Results0
    ),
    (   Results = [_, _|_] -> throw(error(plunit(incompatible_options, Results), _)) ; true   ).

result(fail).
result(throws(_)).
result(all(_)).
result(set(_)).

/* checked_options(Options, Kind, Names, First, Checks, Rest): the settings that
 * sto/1 stands for come first, and what the answer has to satisfy apart. */
checked_options([], _, _, [], [], []).
checked_options([Option|Options], Kind, Names, First, Checks, Rest) :-
    (   var(Option) -> instantiation_error(Option)
    ;   Option = sto(Trees)
    ->  occurs_check(Trees, Mode),
        First = [occurs_check(Mode)|First1], Checks = Checks1, Rest = Rest1
    ;   Kind == test_option, check(Option, Names, Check)
    ->  First = First1, Checks = [Check|Checks1], Rest = Rest1
    ;   known_option(Kind, Option, Known)
    ->  First = First1, Checks = Checks1, Rest = [Known|Rest1]
    ;   Kind == test_option -> domain_error(plunit:test_option, Option)
    ;   domain_error(plunit:test_set_option, Option)
    ),
    checked_options(Options, Kind, Names, First1, Checks1, Rest1).

occurs_check(Trees, Mode) :-
    (   var(Trees) -> instantiation_error(Trees)
    ;   Trees == finite_trees -> Mode = true
    ;   Trees == rational_trees -> Mode = false
    ;   domain_error(sto, Trees)
    ).

known_option(_, blocked(Why), blocked(Why)).
known_option(_, condition(Goal), condition(Goal)).
known_option(_, setup(Goal), setup(Goal)).
known_option(_, cleanup(Goal), cleanup(Goal)).
known_option(_, timeout(Time), timeout(Time)) :- must_be(number, Time).
known_option(_, occurs_check(Mode), occurs_check(Mode)) :- must_be(oneof([false, true, error]), Mode).
known_option(test_option, fail, fail).
known_option(test_option, nondet, nondet).
known_option(test_option, fixme(Reason), fixme(Reason)).
known_option(test_option, forall(Generator), forall(Generator)).
known_option(test_option, throws(Ball), throws(Ball)).
known_option(test_option, exception(Ball), throws(Ball)).
known_option(test_option, error(Formal), throws(error(Formal, _))).
known_option(test_option, error(Formal, Context), throws(error(Formal, Context))).
known_option(test_option, all(Comparison), all(Comparison)) :- comparison(Comparison).
known_option(test_option, set(Comparison), set(Comparison)) :- comparison(Comparison).

comparison(Goal) :- compound(Goal), compound_name_arity(Goal, _, 2).

/* A comparison names the variable that it looks at, for the message. */
check(true, _, true).
check(true(Goal), _, Goal).
check(Comparison, Names, Check) :-
    (   Comparison = (A == B) ; Comparison = (A = B)
    ;   Comparison = (A =:= B) ; Comparison = (A =@= B)
    ),
    !,
    (   ( named(A, Names, Name) ; named(B, Names, Name) )
    ->  Check = cmp(Name, Comparison)
    ;   Check = Comparison
    ).

named(X, Names, Name) :- var(X), member(Name=V, Names), V == X, !.


                 /*******************************
                 *            RUNNING           *
                 *******************************/

run_tests :- run_tests(all).

run_tests(Set) :- run_tests(Set, []).

run_tests(Set, Options) :-
    must_be(list, Options),
    run_flags(Options, Flags),
    (   ( var(Set) ; Set == all )
    ->  findall(Unit-all, unit(Unit, _, _, _, _), Selected)
    ;   selected(Set, Selected, [])
    ),
    with_flags(Flags, run(Selected, Summary)),
    (   option(summary(Given), Options)
    ->  Given = Summary
    ;   get_dict(failed, Summary, 0)
    ).

selected(Set, Selected, Rest) :-
    (   var(Set) -> instantiation_error(Set)
    ;   Set == [] -> Selected = Rest
    ;   Set = [First|Others]
    ->  selected(First, Selected, Selected1),
        selected(Others, Selected1, Rest)
    ;   Set = Unit:Tests
    ->  known_unit(Unit),
        (   var(Tests) -> Names = all
        ;   ( Tests == [] ; Tests = [_|_] ) -> must_be(list, Tests), Names = Tests
        ;   Names = [Tests]
        ),
        Selected = [Unit-Names|Rest]
    ;   known_unit(Set),
        Selected = [Set-all|Rest]
    ).

known_unit(Unit) :-
    must_be(atom, Unit),
    (   unit(Unit, _, _, _, _) -> true ; existence_error(unit_test, Unit)   ).

/* What a run has counted so far is the value of a global variable, as a
 * repeated test fails back into its generator. A run that a test starts counts
 * for itself. */
run(Selected, Summary) :-
    (   nb_current(plunit_counts, Outer) -> true ; Outer = []   ),
    setup_call_cleanup(
        nb_setval(plunit_counts, counts(0, 0, 0, 0, 0, 0, 0)),
        counted_run(Outer, Selected, Summary),
        nb_setval(plunit_counts, Outer)).

count_place(failed, 1).
count_place(passed, 2).
count_place(fixme(failed), 3).
count_place(fixme(passed), 4).
count_place(fixme(nondet), 5).
count_place(assertions, 6).
count_place(repetitions, 7).

counted(What, N) :-
    count_place(What, Place),
    nb_getval(plunit_counts, Counts),
    arg(Place, Counts, N).

count(What) :- count(What, 1).

count(What, More) :-
    counted(What, N0),
    N is N0+More,
    set_count(What, N).

set_count(What, N) :-
    count_place(What, Place),
    nb_getval(plunit_counts, Counts0),
    Counts0 =.. [counts|List0],
    replaced(Place, List0, N, List),
    Counts =.. [counts|List],
    nb_setval(plunit_counts, Counts).

replaced(Place, [X|List0], N, [Y|List]) :-
    (   Place =:= 1 -> Y = N, List = List0
    ;   Y = X, Place1 is Place-1, replaced(Place1, List0, N, List)
    ).

/* The outcomes in the form of the summary. A test that is stopped by its time
 * limit has failed. */
outcomes([failed-Failed, fixme-Fixme, passed-Passed, timeout-0]) :-
    counted(failed, Failed),
    counted(passed, Passed),
    counted_fixme(F, P, N),
    Fixme is F+P+N.

counted_fixme(Failed, Passed, Nondet) :-
    counted(fixme(failed), Failed),
    counted(fixme(passed), Passed),
    counted(fixme(nondet), Nondet).

counted_run(Outer, Selected, Summary) :-
    (   Outer == [] -> retractall(fixme(_, _, _, _, _)) ; true   ),
    timed(run_selected(Selected, Total, Blocked), Time),
    length(Blocked, B),
    outcomes(Outcomes),
    dict_create(Summary, plunit, [blocked-B, total-Total|Outcomes]),
    message(silent, Summary),
    report(Total, Blocked, Time),
    (   current_prolog_flag(plunit_cleanup, true), Outer == []
    ->  retractall(fixme(_, _, _, _, _))
    ;   true
    ).

run_selected(Selected, Total, Blocked) :-
    planned(Selected, Units, Total, Blocked),
    limits_are_kept(Units),
    message(informational, jobs(1)),
    run_units(Units, 0, Total).

/* The conditions are looked at before anything runs, so that the number of the
 * tests is known. */
planned([], [], 0, []).
planned([Unit-Names|Selected], Units, Total, Blocked) :-
    unit(Unit, Module, _, _, Options),
    (   wanted_unit(Unit, Module, Options)
    ->  findall(Test, selected_test(Names, Module, Test), Tests0),
        wanted_tests(Tests0, Unit, Module, Tests, Blocked0)
    ;   Tests = [], Blocked0 = []
    ),
    length(Tests, N),
    length(Blocked0, B),
    (   Tests == [] -> Units = Units1
    ;   Units = [run(Unit, Module, Options, Tests, N, B)|Units1]
    ),
    append(Blocked0, Blocked1, Blocked),
    planned(Selected, Units1, Total1, Blocked1),
    Total is Total1+N.

wanted_unit(Unit, Module, Options) :-
    (   memberchk(blocked(Why), Options)
    ->  (   current_prolog_flag(plunit_silent, true) -> true
        ;   message(informational, blocked(unit(Unit, Why)))
        ),
        fail
    ;   condition_holds(Options, Module, unit(Unit))
    ).

wanted_tests([], _, _, [], []).
wanted_tests([Test|Tests0], Unit, Module, Tests, Blocked) :-
    Test = test(Name, File, Line, Options, _),
    (   memberchk(blocked(Why), Options)
    ->  Tests = Tests1, Blocked = [blocked(Unit:Name, File:Line, Why)|Blocked1]
    ;   condition_holds(Options, Module, test(Unit, Name, Line))
    ->  Tests = [Test|Tests1], Blocked = Blocked1
    ;   Tests = Tests1, Blocked = Blocked1
    ),
    wanted_tests(Tests0, Unit, Module, Tests1, Blocked1).

condition_holds(Options, Module, Where) :-
    (   memberchk(condition(Goal), Options)
    ->  captured(attempt(Module:Goal, How), Output),
        (   How = throw(_) -> message(error, error(condition, Where, Output, How)), fail
        ;   How == true
        )
    ;   true
    ).

selected_test(Names, Module, Test) :-
    (   Names == all -> true ; member(Name, Names)   ),
    unit_test(Module, Name, Test).

unit_test(Module, Name, test(Name, File, Line, Options, Body)) :-
    clause(Module:'unit test'(Name, Line, Options, Body), true, Ref),
    clause_property(Ref, file(File)).

/* What was counted and recorded is all that stays of a unit and of a test: no bindings, and no
 * conditions of an answer that is not settled. */
run_units([], _, _).
run_units([run(Unit, Module, Options, Tests, N, Blocked)|Units], K0, Total) :-
    \+ \+ run_unit(Unit, Module, Options, Tests, N, Blocked, K0, Total),
    K is K0+N,
    run_units(Units, K, Total).

/* The tests of a unit that cannot be prepared have failed. */
run_unit(Unit, Module, Options, Tests, N, Blocked, K, Total) :-
    captured(prepared(Options, Module, How), Output),
    (   How == true
    ->  run_tests_of(Unit, Module, Options, Tests, N, Blocked, K, Total),
        cleaned(Options, Module)
    ;   message(error, error(setup, unit(Unit), Output, How)),
        count(failed, N)
    ).

run_tests_of(Unit, Module, Options, Tests, N, Blocked, K, Total) :-
    message(silent, begin(Unit)),
    message(informational, begin(Unit)),
    outcomes(Before),
    timed(run_each(Tests, Unit, Module, Options, K, Total), Time),
    outcomes(After),
    differences(Before, After, Outcomes),
    dict_create(Counts, plunit, [blocked-Blocked, total-N, time-Time|Outcomes]),
    message(silent, end(Unit, Counts)),
    message(informational, end(Unit, Counts)).

differences([], [], []).
differences([Key-N0|Before], [Key-N1|After], [Key-N|Differences]) :-
    N is N1-N0,
    differences(Before, After, Differences).

run_each([], _, _, _, _, _).
run_each([Test|Tests], Unit, Module, Options, K0, Total) :-
    K is K0+1,
    \+ \+ run_test(Test, Unit, Module, Options, K, Total),
    run_each(Tests, Unit, Module, Options, K, Total).

run_test(Test, Unit, Module, UnitOptions, K, Total) :-
    Test = test(Name, _, _, Options, _),
    (   memberchk(forall(Generator), Options)
    ->  set_count(repetitions, 0),
        counted(failed, F0),
        timed(repeated(Generator, Test, Unit, Module, UnitOptions, K, Total), Time),
        counted(failed, F1),
        counted(repetitions, N),
        F is F1-F0,
        message(information, progress(Unit:Name, forall(N, F), K/Total, Time))
    ;   run_one(Test, Unit, Module, UnitOptions, K, Total)
    ).

repeated(Generator, Test, Unit, Module, UnitOptions, K, Total) :-
    (   catch(Module:Generator, Ball, true),
        (   nonvar(Ball)
        ->  passed_on(Ball),
            Test = test(Name, _, Line, _, _),
            no_time(Time),
            failed(Unit:Name, Line, K/Total, throw(Ball), Time, false-"")
        ;   count(repetitions),
            counted(repetitions, I),
            run_one(Test, Unit, Module, UnitOptions, forall(Generator, K-I), Total)
        ),
        fail
    ;   true
    ).

run_one(Test, Unit, Module, UnitOptions, Number, Total) :-
    Test = test(Name, File, Line, Options, _),
    Id = Unit:Name,
    message(information, begin(Id, File:Line, Number/Total)),
    counted(assertions, A0),
    setup_call_cleanup(
        asserta(running(Id, File:Line, Number/Total), Ref),
        with_occurs_check(Test, Module, UnitOptions, Outcome0, Time, Output),
        erase(Ref)),
    message(information, end(Id, File:Line, Number/Total)),
    counted(assertions, A),
    (   A > A0, ( Outcome0 == passed ; Outcome0 == nondet ) -> Outcome = failed(assertion)
    ;   Outcome = Outcome0
    ),
    (   memberchk(fixme(Reason), Options)
    ->  (   Outcome = failed(_) -> How = failed ; How = Outcome   ),
        count(fixme(How)),
        assertz(fixme(Unit, Name, Line, Reason, How)),
        message(information, progress(Id, fixme(How), Number/Total, Time))
    ;   Outcome == passed
    ->  count(passed),
        message(information, progress(Id, passed, Number/Total, Time))
    ;   Outcome == nondet
    ->  count(passed),
        message(warning, nondet(File:Line, Id, Number))
    ;   Outcome = failed(Why),
        failed(Id, Line, Number/Total, Why, Time, Output)
    ).

failed(Id, Line, Progress, Why, Time, Output) :-
    count(failed),
    message(information, progress(Id, failed, Progress, Time)),
    message(error, failed(Id, Progress, Line, Why, Time, Output)).

with_occurs_check(Test, Module, UnitOptions, Outcome, Time, Output) :-
    Test = test(_, _, _, Options, _),
    (   (   memberchk(occurs_check(Mode), Options) -> true
        ;   memberchk(occurs_check(Mode), UnitOptions) -> true
        ;   current_prolog_flag(plunit_occurs_check, Mode)
        ),
        current_prolog_flag(occurs_check, Before),
        Mode \== Before
    ->  setup_call_cleanup(set_prolog_flag(occurs_check, Mode),
                           one_test(Test, Module, UnitOptions, Outcome, Time, Output),
                           set_prolog_flag(occurs_check, Before))
    ;   one_test(Test, Module, UnitOptions, Outcome, Time, Output)
    ).

/* What is written while a test is prepared is shown only if that goes wrong. */
one_test(test(_, _, _, Options, Body), Module, UnitOptions, Outcome, Time, Output) :-
    captured(prepared(Options, Module, How), Output0),
    (   How == true
    ->  (   memberchk(timeout(Limit), Options) -> true
        ;   memberchk(timeout(Limit), UnitOptions) -> true
        ;   current_prolog_flag(plunit_timeout, Limit)
        ),
        captured(( outcome(Options, Module, Body, Limit, Outcome, Time), cleaned(Options, Module) ),
                 Output)
    ;   Outcome = failed(setup_failed(How)),
        no_time(Time),
        Output = Output0
    ).

prepared(Options, Module, How) :-
    (   memberchk(setup(Goal), Options) -> attempt(Module:Goal, How) ; How = true   ).

/* A clean-up that goes wrong does not change what the test has given. */
cleaned(Options, Module) :-
    (   memberchk(cleanup(Goal), Options)
    ->  attempt(Module:Goal, How),
        (   How == true -> true
        ;   How = throw(Ball) -> print_message(warning, Ball)
        ;   print_message(warning, goal_failed(Goal, '(cleanup handler)'))
        )
    ;   true
    ).

/* attempt(Goal, How): How is true, false or throw(Ball). */
attempt(Goal, How) :-
    catch(( call(Goal) -> How = true ; How = false ), Ball, ( passed_on(Ball), How = throw(Ball) )).

/* The end of the program is not for a test to catch. */
passed_on(Ball) :- ( nonvar(Ball), Ball = unwind(_) -> throw(Ball) ; true ).

outcome(Options, Module, Body, Limit, Outcome, Time) :-
    (   memberchk(true(Checks), Options)
    ->  timed(answered(Body, Limit, Answer), Time),
        (   Answer = true(Det)
        ->  wrong_answers(Checks, Module, Wrong),
            (   Wrong = [_|_] -> Outcome = failed(Wrong)
            ;   ( Det == true ; memberchk(nondet, Options) ) -> Outcome = passed
            ;   Outcome = nondet
            )
        ;   not_true(Answer, Why), Outcome = failed(Why)
        )
    ;   memberchk(fail, Options)
    ->  timed(answered(Body, Limit, Answer), Time),
        (   Answer == false -> Outcome = passed
        ;   Answer = true(_) -> Outcome = failed(succeeded)
        ;   Outcome = failed(Answer)
        )
    ;   memberchk(throws(Expected), Options)
    ->  timed(answered(Body, Limit, Answer), Time),
        (   Answer = throw(Ball)
        ->  (   subsumes_term(Expected, Ball) -> Outcome = passed
            ;   Outcome = failed(wrong_error(Expected, Ball))
            )
        ;   Answer = true(_) -> Outcome = failed(no_exception)
        ;   Outcome = failed(failed)
        )
    ;   (   memberchk(all(Comparison), Options) -> Kind = all
        ;   memberchk(set(Comparison), Options), Kind = set
        ),
        compound_name_arguments(Comparison, _, [Template, _]),
        timed(answered(findall(Template, Body, Found), Limit, Answer), Time),
        (   Answer = true(_) -> compared(Kind, Module, Comparison, Found, Outcome)
        ;   not_true(Answer, Why), Outcome = failed(Why)
        )
    ).

not_true(false, failed).
not_true(throw(Ball), throw(Ball)).

wrong_answers([], _, []).
wrong_answers([Check|Checks], Module, Wrong) :-
    (   nonvar(Check), Check = cmp(_, Goal) -> true ; Goal = Check   ),
    attempt(Module:Goal, How),
    (   How == true -> Wrong = Wrong1
    ;   How == false -> Wrong = [wrong_answer(Check)|Wrong1]
    ;   How = throw(Ball), Wrong = [cmp_error(Goal, Ball)|Wrong1]
    ),
    wrong_answers(Checks, Module, Wrong1).

compared(Kind, Module, Comparison, Found0, Outcome) :-
    compound_name_arguments(Comparison, Name, [Template, Expected0]),
    (   Kind == set
    ->  attempt(( sort(Expected0, Expected), sort(Found0, Found) ), How0)
    ;   Expected = Expected0, Found = Found0, How0 = true
    ),
    (   How0 == true
    ->  compound_name_arguments(Goal, Name, [Found, Expected]),
        attempt(Module:Goal, How)
    ;   How = How0, Expected = Expected0
    ),
    (   How == true -> Outcome = passed
    ;   compound_name_arguments(Shown, Name, [Template, Expected]),
        Collected =.. [Kind, Shown],
        (   How = throw(Ball) -> Outcome = failed([cmp_error(Collected, Ball)])
        ;   Outcome = failed([wrong_answer(Collected, Found)])
        )
    ).

/* answered(Goal, Limit, Answer): true(Det), false or throw(Ball), where Det says
 * whether nothing else was left to try. */
answered(Goal, Limit, Answer) :-
    catch(( limited(deterministic(Goal, Det), Limit) -> Answer = true(Det) ; Answer = false ),
          Ball,
          ( passed_on(Ball), Answer = throw(Ball) )).

deterministic(Goal, Det) :-
    call_cleanup(Goal, Exit = true),
    (   Exit == true -> Det = true ; Det = false   ).

:- if(exists_source(library(time))).
:- autoload(library(time), [call_with_time_limit/2]).

limited(Goal, Limit) :-
    (   Limit > 0 -> call_with_time_limit(Limit, Goal) ; call(Goal)   ).

limits_are_kept(_).
:- else.
limited(Goal, _) :- call(Goal).

/* Nobody should count on a time limit that is not there. */
limits_are_kept(Units) :-
    default(plunit_timeout, Default, _),
    (   (   current_prolog_flag(plunit_timeout, Limit), Limit =\= Default
        ;   member(run(_, _, Options, Tests, _, _), Units),
            (   member(timeout(Limit), Options)
            ;   member(test(_, _, _, OfTest, _), Tests), member(timeout(Limit), OfTest)
            )
        ),
        Limit > 0
    ->  message(warning, no_time_limits)
    ;   true
    ).
:- endif.

/* captured(Goal, Output): Output is false-Text, the form that it has in the
 * messages. Text is what Goal has written, unless that was printed at once. */
captured(Goal, false-Text) :-
    (   current_prolog_flag(plunit_output, always) -> once(Goal), Text = ""
    ;   (   stream_property(user_output, tty(true)) -> Color = true ; Color = false   ),
        with_output_to(string(Text), Goal, [capture([user_output, user_error]), color(Color)])
    ).

timed(Goal, Time) :-
    statistics(cputime, Cpu0),
    statistics(inferences, Inferences0),
    get_time(Wall0),
    once(Goal),
    get_time(Wall1),
    statistics(inferences, Inferences1),
    statistics(cputime, Cpu1),
    Cpu is Cpu1-Cpu0,
    Inferences is Inferences1-Inferences0,
    Wall is Wall1-Wall0,
    dict_create(Time, time, [cpu-Cpu, inferences-Inferences, wall-Wall]).

no_time(Time) :- dict_create(Time, time, [cpu-0.0, inferences-0, wall-0.0]).

report(Total, Blocked, Time) :-
    current_prolog_flag(plunit_silent, Silent),
    (   ( Blocked == [] ; Silent == true ) -> true
    ;   length(Blocked, B),
        message(informational, blocked(B, Blocked))
    ),
    counted_fixme(FixmeFailed, FixmePassed, FixmeNondet),
    message(informational, fixme(FixmeFailed, FixmePassed, FixmeNondet)),
    counted(failed, Failed),
    counted(passed, Passed),
    (   Failed > 0
    ->  message(error, failed(Failed)),
        message(warning, timeout(0)),
        (   Silent == true -> true
        ;   message(informational, passed(Passed)),
            message(informational, total_time(Time))
        )
    ;   Silent == true -> true
    ;   Total =:= 0, Blocked == [] -> message(informational, no_tests)
    ;   message(informational, all_passed(Total, Passed, Time))
    ).


                 /*******************************
                 *        HOOKS, QUESTIONS      *
                 *******************************/

/* A test goes on after an assertion that fails, so that all of them are seen. */
prolog:assertion_failed(Reason, Goal) :-
    running(Id, _:Line, Number/_),
    !,
    count(assertions),
    message(error, failed_assertion(Id, Line, -, Number, Reason, Goal)).

/* After make/0 has loaded files again, their tests run again. */
prolog:make_hook(after, Files) :-
    current_prolog_flag(plunit_run, Run),
    (   Run == make
    ->  findall(Unit, ( unit(Unit, _, _, File, _), memberchk(File, Files) ), Units),
        Units \== []
    ;   Run == make(all), Units = all
    ),
    run_tests(Units).

/* The tests of FILE.pl can be in FILE.plt. */
load_test_files(Options) :-
    findall(Test, test_file(Test), Tests0),
    sort(Tests0, Tests),
    findall(Test, ( member(Test, Tests), \+ source_file(Test) ), New),
    length(Tests, Count),
    length(New, Loaded),
    (   New == [] -> true
    ;   must_be(list, Options),
        forall(member(Test, New),
               load_files(plunit:Test, [if(not_loaded), imports([])|Options]))
    ),
    message(informational, test_files(Count, Loaded)).

test_file(Test) :-
    source_file(File),
    file_name_extension(Base, Extension, File),
    Extension \== plt,
    file_name_extension(Base, plt, Test),
    exists_file(Test).

current_test_unit(Unit, Options) :- unit(Unit, _, _, _, Options).

current_test(Unit, Name, Line, Body, Options) :-
    unit(Unit, Module, _, _, _),
    clause(Module:'unit test'(Name, Line, Options, Body), true).

running_tests :-
    findall(running(Id, Place, Progress, main), running(Id, Place, Progress), Running),
    Running \== [],
    message(informational, running(Running)).

test_report(What) :-
    (   What = fixme
    ->  findall(fixme(Unit, Name, Line, Reason, How),
                ( member(How, [failed, passed, nondet]), fixme(Unit, Name, Line, Reason, How) ),
                Tests),
        how_many(failed, Tests, Failed),
        how_many(passed, Tests, Passed),
        how_many(nondet, Tests, Nondet),
        message(informational, fixme(Failed, Passed, Nondet)),
        message(informational, fixme(Tests))
    ;   domain_error(report_class, What)
    ).

how_many(How, Tests, N) :-
    aggregate_all(count, member(fixme(_, _, _, _, How), Tests), N).


                 /*******************************
                 *            MESSAGES          *
                 *******************************/

message(Kind, Term) :- print_message(Kind, plunit(Term)).

prolog:message(plunit(Term)) --> { nonvar(Term) }, plunit_message(Term).

prolog:error_message(context_error(plunit_close(Unit, Open))) -->
    [ 'PL-Unit: cannot close unit ~w: '-[Unit] ],
    (   { Open == (-) } -> [ 'no open unit' ] ; [ 'current unit is ~w'-[Open] ]   ).
prolog:error_message(plunit(incompatible_options, Options)) -->
    [ 'PL-Unit: incompatible test-options: ~p'-[Options] ].

plunit_message(sto(Trees)) -->
    [ 'Option ~q is ignored.  See `occurs_check` option.'-[sto(Trees)] ].
plunit_message(test_files(Files, Loaded)) -->
    [ 'Found ~D .plt test files, loaded ~D'-[Files, Loaded] ].
plunit_message(no_time_limits) -->
    [ 'PL-Unit: library(time) is not available: tests run without a time limit' ].
plunit_message(jobs(N)) -->
    (   { N =:= 1 } -> [] ; [ 'Testing with ~D parallel jobs'-[N] ]   ).
plunit_message(begin(Unit)) -->
    (   { at_terminal } -> [] ; [ 'Start unit: ~w~n'-[Unit], flush ]   ).
plunit_message(begin(Id, _, Progress)) -->
    { progress_text(Progress, Number), name_text(Id, Name) },
    (   { at_terminal } -> [ at_same_line, '\r[~w] ~w ..~w'-[Number, Name, '\e[K'], flush ]
    ;   [ '[~w] ~w ..'-[Number, Name], flush ]
    ).
plunit_message(end(_, _, _)) --> [].
plunit_message(end(Unit, Counts)) -->
    { get_dict(time, Counts, Time), get_dict(cpu, Time, Cpu), get_dict(failed, Counts, Failed) },
    (   { at_terminal } -> []
    ;   { Failed =:= 0 } -> [ 'End unit ~w: passed (~3f sec CPU)'-[Unit, Cpu] ]
    ;   [ ansi(error, 'End unit ~w: **FAILED (~3f sec CPU)', [Unit, Cpu]) ]
    ).
plunit_message(progress(_, Status, _, Time)) -->
    (   { progress_tag(Status, Tag, Style) }
    ->  { line_width(Width), Column is Width-8, get_dict(wall, Time, Wall) },
        [ at_same_line, ansi(Style, '~`.t ~w (~3f sec)~*|', [Tag, Wall, Column]) ],
        (   { at_terminal } -> [ flush ] ; []   )
    ;   []
    ).
plunit_message(nondet(Place, Id, _)) -->
    test_place(Place, Id),
    [ ': Test succeeded with choicepoint'-[] ].
plunit_message(failed(Id, Progress, Line, Why, _, _-Output)) -->
    { file_of_test(Id, Line, File) },
    test_place(File:Line, Id),
    repetition(Progress),
    [ ': '-[] ],
    reason(Why),
    output(Output).
plunit_message(failed_assertion(Id, Line, Place, _, Reason, Goal)) -->
    { file_of_test(Id, Line, File), shown_goal(Goal, Shown) },
    test_place(File:Line, Id),
    [ ': assertion'-[] ],
    (   { Place == (-) } -> []
    ;   { Place = File:At } -> [ ' at line ~w'-[At] ]
    ;   [ ' at ', url(Place) ]
    ),
    (   { Reason == fail } -> [ ' failed'-[] ]
    ;   { message_text(Reason, Text) }, [ ' raised "~w"'-[Text] ]
    ),
    [ '\n\t', 'Assertion: ~p'-[Shown] ].
plunit_message(error(Step, Where, _, How)) -->
    (   { Where = unit(Unit) } -> [ 'PL-Unit: unit ~w: '-[Unit] ]
    ;   { Where = test(Unit, Name, Line), file_of_test(Unit:Name, Line, File) },
        [ url(File:Line), ':'-[], nl, '    ' ]
    ),
    (   { How = throw(Ball) } -> { message_text(Ball, Text) }, [ 'error in ~w: ~w'-[Step, Text] ]
    ;   [ 'setup failed in ~w'-[Step] ]
    ).
plunit_message(blocked(unit(Unit, Why))) --> [ 'PL-Unit: ~w blocked: ~w'-[Unit, Why] ].
plunit_message(blocked(N, Tests)) -->
    (   { N =:= 1 } -> [ 'one test is blocked'-[] ] ; [ '~D tests are blocked'-[N] ]   ),
    (   { yes(plunit_show_blocked) } -> [ ':'-[] ], blocked_tests(Tests)
    ;   [ ' (use run_tests/2 with ', ansi(code, 'show_blocked(true)', []), ' for details)'-[] ]
    ).
plunit_message(fixme(Failed, Passed0, Nondet)) -->
    { Passed is Passed0+Nondet },
    (   { Failed+Passed =:= 0 } -> []
    ;   { Passed =:= 0 } -> [ 'all ~D tests flagged FIXME failed'-[Failed] ]
    ;   { Nondet =:= 0 } -> [ 'FIXME: ~D failed; ~D passed'-[Failed, Passed] ]
    ;   [ 'FIXME: ~D failed; ~D passed; (~D nondet)'-[Failed, Passed, Nondet] ]
    ).
plunit_message(fixme(Tests)) --> fixme_tests(Tests).
plunit_message(failed(N)) -->
    (   { N =:= 0 } -> [] ; { N =:= 1 } -> [ '1 test failed'-[] ] ; [ '~D tests failed'-[N] ]   ).
plunit_message(timeout(N)) --> (   { N =:= 0 } -> [] ; [ '~D tests timed out'-[N] ]   ).
plunit_message(passed(N)) --> [ '~D tests passed'-[N] ].
plunit_message(total_time(Time)) --> [ 'Test run completed'-[] ], run_time(Time).
plunit_message(all_passed(Total, Passed, Time)) -->
    (   { Total =:= 1, Passed =:= 1 } -> [ 'test passed' ]
    ;   { Total =:= Passed } -> [ 'All ~D tests passed'-[Total] ]
    ;   { More is Passed-Total }, [ 'All ~D (+~D sub-tests) tests passed'-[Total, More] ]
    ),
    run_time(Time).
plunit_message(no_tests) --> [ 'No tests to run' ].
plunit_message(running(Tests)) -->
    (   { Tests == [] } -> [ 'PL-Unit: no tests running' ]
    ;   { Tests = [Test] } -> [ 'PL-Unit: running ' ], running_test(Test)
    ;   [ 'PL-Unit: running tests:' ], running_tests(Tests)
    ).

yes(Flag) :- current_prolog_flag(Flag, true).

run_time(Time) -->
    { get_dict(wall, Time, Wall), get_dict(cpu, Time, Cpu) },
    [ ' in ~3f seconds (~3f cpu)'-[Wall, Cpu] ].

running_tests([]) --> [].
running_tests([Test|Tests]) --> [ nl, '\t' ], running_test(Test), running_tests(Tests).

running_test(running(Unit:Name, Place, _, Thread)) -->
    (   { Thread == main } -> [] ; [ ' [~w] '-[Thread] ]   ),
    [ '~q:~q at '-[Unit, Name], url(Place) ].

blocked_tests([]) --> [].
blocked_tests([blocked(Id, Place, Why)|Tests]) -->
    [ nl ], test_place(Place, Id), [ ': ~w'-[Why] ],
    blocked_tests(Tests).

fixme_tests([]) --> [].
fixme_tests([fixme(Unit, Name, Line, Reason, How)|Tests]) -->
    { file_of_test(Unit:Name, Line, File) },
    (   { How == failed } -> [ 'FIXME: ~w: ~w'-[File:Line, Reason] ]
    ;   { How == passed } -> [ 'FIXME: ~w: passed ~w'-[File:Line, Reason] ]
    ;   [ 'FIXME: ~w: passed (nondet) ~w'-[File:Line, Reason] ]
    ),
    (   { Tests == [] } -> [] ; [ nl ]   ),
    fixme_tests(Tests).

test_place(Place, Id) --> [ url(Place), ':'-[], nl, '    ', 'test ', ansi(code, '~q', [Id]) ].

output(Text) --> ( { Text == "" } -> [] ; [ ansi(code, '~N~s', [Text]) ] ).

repetition(Progress) -->
    (   { Progress = forall(Generator, _-I)/_ }
    ->  [ ' (~d-th forall generator = '-[I], ansi(code, '~p', [Generator]), ')'-[] ]
    ;   []
    ).

reason(Why) --> { is_list(Why) }, !, [ nl ], wrong(Why).
reason(wrong_error(Expected, Ball)) --> !,
    [ 'wrong error'-[] ], expected_got(Expected, Ball).
reason(setup_failed(_)) --> !, [ 'test setup goal failed' ].
reason(throw(Ball)) --> { nonvar(Ball), Ball = error(_, _) }, !,
    { message_text(Ball, Text) }, [ 'received error: ~w'-[Text] ].
reason(Why) --> [ '~p'-[Why] ].

wrong([]) --> [].
wrong([Answer|Answers]) --> wrong_answer(Answer), [ nl ], wrong(Answers).

wrong_answer(cmp_error(_, Ball)) --> !,
    { message_text(Ball, Text) }, [ 'Comparison error: ~w'-[Text] ].
wrong_answer(wrong_answer(Collected, Found)) -->
    { compound(Collected), Collected =.. [Kind, Comparison], comparison(Comparison) }, !,
    { arg(2, Comparison, Expected) },
    [ 'wrong "~w" answer:'-[Kind], nl,
      '    Expected: ~q'-[Expected], nl,
      '       Found: ~q'-[Found]
    ].
wrong_answer(wrong_answer(Check)) -->
    { nonvar(Check), ( Check = cmp(Name, Goal) -> true ; Goal = Check ), comparison(Goal) }, !,
    { compound_name_arguments(Goal, Op, [Got, Expected]) },
    (   { Goal == Check } -> [ 'wrong answer (compared using ~w)'-[Op] ]
    ;   [ 'wrong answer for ', ansi(code, '~w', [Name]), ' (compared using ~w)'-[Op] ]
    ),
    expected_got(Expected, Got).
wrong_answer(Answer) --> [ '~p'-[Answer] ].

/* Expected and Got share the names of their variables. */
expected_got(Expected0, Got0) -->
    { copy_term(Expected0-Got0, Expected-Got, Goals),
      numbervars(Expected-Got-Goals, 0, _),
      Options = [ numbervars(true), quoted(true), portray(true), max_depth(100), attributes(portray) ]
    },
    [ nl, '    Expected: '-[], '~W'-[Expected, Options], nl,
      '    Got:      '-[], '~W'-[Got, Options]
    ],
    (   { Goals == [] } -> []
    ;   [ nl, '       with: '-[], '~W'-[Goals, Options] ]
    ).

message_text(Term, Text) :- '$messages':message_to_string(Term, Text).

/* Goals of built-ins are shown without the module. */
shown_goal(Goal, Shown) :-
    (   nonvar(Goal), Goal = _:Plain, callable(Plain), predicate_property(system:Plain, built_in)
    ->  Shown = Plain
    ;   Shown = Goal
    ).

/* A test may come from a text that the file of the unit includes. */
file_of_test(Unit:Name, Line, File) :-
    unit(Unit, Module, _, Default, _),
    (   clause(Module:'unit test'(Name, Line, _, _), true, Ref), clause_property(Ref, file(File0))
    ->  File = File0
    ;   File = Default
    ).

progress_tag(passed, passed, comment).
progress_tag(failed, '**FAILED', error).
progress_tag(fixme(How), Tag, Style) :-
    (   How == passed -> Tag = passed, Style = comment ; Tag = fixme, Style = warning   ).
progress_tag(nondet, '**NONDET', warning).
progress_tag(timeout(_), '**TIMEOUT', warning).

progress_text(Number/Total, Text) :-
    (   Number = forall(_, K-I) -> format(string(Text), '~w-~w/~w', [K, I, Total])
    ;   format(string(Text), '~w/~w', [Number, Total])
    ).

/* The name of a test has to leave room for the outcome on its line. */
name_text(Unit:Name, Text) :-
    format(string(Full), '~w:~w', [Unit, Name]),
    line_width(Width),
    Room is max(20, Width-42),
    string_length(Full, Length),
    (   Length =< Room -> Text = Full
    ;   Left is (Room-1)//2-1,
        Right is Room-2-Left,
        sub_string(Full, 0, Left, _, Start),
        sub_string(Full, _, Right, 0, End),
        format(string(Text), '~s..~s', [Start, End])
    ).

at_terminal :-
    current_prolog_flag(plunit_format, tty),
    stream_property(user_output, tty(true)).

% A terminal that is too narrow for a line of dots is treated as an ordinary one.
line_width(Width) :-
    (   at_terminal,
        predicate_property(system:tty_size(_, _), defined),
        catch(system:tty_size(_, Columns), error(_, _), fail),
        Columns > 25
    ->  Width = Columns
    ;   Width = 80
    ).
