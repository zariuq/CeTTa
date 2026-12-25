/* Which options a predicate takes, on which argument, and what values they
 * may have. A text says it with the directive predicate_options/3, and
 * derive_predicate_options/0 finds it in the clauses that are loaded. */
:- module(predicate_options, [
    predicate_options/3, assert_predicate_options/4, current_option_arg/2,
    current_predicate_option/3, check_predicate_option/3, current_predicate_options/3,
    retractall_predicate_options/0, derived_predicate_options/3, derived_predicate_options/1,
    check_predicate_options/0, derive_predicate_options/0, check_predicate_options/1,
    check_raw_option_access/0, check_raw_option_access/1
]).
:- autoload(library(lists)).
:- autoload(library(error)).
:- autoload(library(listing)).
:- autoload(library(prolog_clause)).
:- meta_predicate
    predicate_options(:, +, +), assert_predicate_options(:, +, +, ?), current_option_arg(:, ?),
    current_predicate_option(:, ?, ?), check_predicate_option(:, ?, ?),
    current_predicate_options(:, ?, ?), derived_predicate_options(:, ?, ?),
    check_predicate_options(:), check_raw_option_access(:).

/* declared(Module, Name, Arity, Arg, Options): a directive, as a clause of the
 * text it stands in, so that it goes with the text. Each option is Name(Type)
 * with + or - before a type for an input or an output, or pass_to(M:N/A, Arg)
 * for the options of another predicate. */
:- multifile declared/5.
:- dynamic declared/5.

/* What was found at run time: an argument and its options. */
:- dynamic derived_argument/4, derived_option/5.

/* ----- Declaring ----- */

predicate_options(Spec, Arg, Options) :-
    (   '$own_directive'(predicate_options(_, _, _)), indicator(Spec, Module, PI), known_indicator(PI, Name, Arity),
        options(Options, Module, Terms)
    ->  compile_aux_clauses([predicate_options:declared(Module, Name, Arity, Arg, Terms)])
    ;   throw(error(context_error(nodirective, predicate_options(Spec, Arg, Options)), _))
    ).

indicator(Spec, Module, PI) :-
    strip_module(Spec, Module, PI0),
    ( nonvar(PI0), PI0 = V:_, var(V) -> fail ; PI = PI0 ).

/* Fails for what is no indicator, and raises the errors of functor/3 for the parts of one. */
known_indicator(PI, Name, Arity) :-
    (   var(PI) -> Name = PI, functor(_, Name, 0)
    ;   PI = Name/Arity -> functor(_, Name, Arity)
    ;   PI = Name//N, functor(_, Name, N), Arity is N+2
    ).

options(Options, Module, Terms) :-
    ( is_list(Options) -> true ; type_error(list, Options) ),
    option_terms(Options, Module, Terms).

option_terms([], _, []).
option_terms([Option|Options], Module, [Term|Terms]) :-
    (   var(Option) -> instantiation_error(Option)
    ;   Option = pass_to(PI, Arg)
    ->  indicator(Module:PI, Other, Plain), known_indicator(Plain, Name, Arity),
        Term = pass_to(Other:Name/Arity, Arg)
    ;   Term = Option
    ),
    option_terms(Options, Module, Terms).

/* assert_predicate_options(+PI, ?Arg, +Options, ?New): New is true if nothing was found for this
 * argument before. If it is given as false the call fails where it had to add something. */
assert_predicate_options(Spec, Arg, Options, New) :-
    indicator(Spec, Module, PI), known_indicator(PI, Name, Arity),
    (   is_list(Options) -> true
    ;   unfinished(Options, _), instantiation_error(Options)
    ),
    option_terms(Options, Module, Terms),
    ( var(Arg), known(Module, Name, Arity, Arg0) -> Arg = Arg0 ; true ),
    (   derived_argument(Module, Name, Arity, Known), Known =@= Arg -> Was = true ; Was = false   ),
    findall(Term, ( member(Term, Terms), \+ derived(Module, Name, Arity, Arg, Term) ), Added),
    (   New == false
    ->  Was == true, Added == []
    ;   true
    ),
    ( Was == true -> New0 = false ; New0 = true, assertz(derived_argument(Module, Name, Arity, Arg)) ),
    add(Added, Module, Name, Arity, Arg),
    ( var(New) -> New = New0 ; true ).

derived(Module, Name, Arity, Arg, Term) :-
    derived_option(Module, Name, Arity, Arg0, Term0), Arg0 =@= Arg, Term0 =@= Term, !.

add([], _, _, _, _).
add([Term|Terms], Module, Name, Arity, Arg) :-
    ( derived(Module, Name, Arity, Arg, Term) -> true
    ; assertz(derived_option(Module, Name, Arity, Arg, Term)) ),
    add(Terms, Module, Name, Arity, Arg).

retractall_predicate_options :-
    retractall(derived_argument(_, _, _, _)),
    retractall(derived_option(_, _, _, _, _)).

/* ----- Asking ----- */

/* An argument that takes options. */
known(Module, Name, Arity, Arg) :- system_options(Module, Name, Arity, Arg, _).
known(Module, Name, Arity, Arg) :- declared(Module, Name, Arity, Arg, _).
known(Module, Name, Arity, Arg) :- derived_argument(Module, Name, Arity, Arg).

/* An option as it was declared. Those of all arguments of a predicate are one collection. */
declaration(Module, Name, Arity, Option) :-
    (   system_options(Module, Name, Arity, _, Options), member(Option, Options)
    ;   declared(Module, Name, Arity, _, Options), member(Option, Options)
    ;   derived_option(Module, Name, Arity, _, Option)
    ).

/* The options of a predicate with those of the predicates it passes them to. Via has the ones that
 * led here. */
option_of(Module, Name, Arity, Via, Option) :-
    declaration(Module, Name, Arity, Term),
    (   nonvar(Term), Term = pass_to(Other:Name1/Arity1, Arg)
    ->  Step = Other:Name1/Arity1-Arg,
        \+ ( member(Before, Via), Before =@= Step ),
        table_of(Other, Table),
        option_of(Table, Name1, Arity1, [Step|Via], Option)
    ;   Option = Term
    ).

/* A module without declarations of its own has those of the module it inherits from. */
table_of(Module, Table) :-
    (   \+ known(Module, _, _, _), import_module(Module, Parent) -> table_of(Parent, Table)
    ;   Table = Module
    ).

/* argument(+Spec, -Module, -Name, -Arity, ?Arg): one answer for each declaration. A predicate that
 * is given is looked up from the module of the call, and one that is not is any that the module
 * itself declares. */
argument(Spec, Module, Name, Arity, Arg) :-
    specified(Spec, Module0, Name, Arity, Given),
    (   Given == true
    ->  home(Module0, Name, Arity, Home),
        findall(Arg0, known(Home, Name, Arity, Arg0), Args),
        Module = Home,
        member(Arg, Args)
    ;   findall(a(Module0,Name,Arity,Arg), known(Module0, Name, Arity, Arg), All),
        member(a(Module0,Name,Arity,Arg), All),
        Module = Module0
    ).

/* What a possibly partial M:Name/Arity says. Given is true if it names one predicate. */
specified(Spec, Module, Name, Arity, Given) :-
    strip_module(Spec, Module0, PI0),
    (   nonvar(PI0), PI0 = Module1:PI1 -> Module = Module1, PI = PI1
    ;   Module = Module0, PI = PI0
    ),
    PI = Name/Arity,
    ( var(Name) -> true ; atom(Name) ),
    ( var(Arity) -> true ; integer(Arity) ),
    ( ground(Module:PI) -> Given = true ; Given = false ).

/* The module in which a predicate stands that is seen from Module. All that comes with the system
 * is said to stand in the module system. */
home(Module, Name, Arity, Home) :-
    (   known(Module, Name, Arity, _) -> Home = Module
    ;   functor(Head, Name, Arity),
        predicate_property(Module:Head, implementation_module(Home0))
    ->  ( module_property(Home0, class(system)) -> Home = system ; Home = Home0 )
    ;   Home = Module
    ).

/* A library is not loaded only to ask about its options. */
as_loaded(Goal) :-
    current_prolog_flag(autoload, Flag),
    setup_call_cleanup(set_prolog_flag(autoload, false), once(Goal), set_prolog_flag(autoload, Flag)).

current_option_arg(Spec, Arg) :-
    arguments(Spec, All),
    member(a(Spec,Arg), All).

/* The answers of argument/5 with the specification they complete. */
arguments(Spec, All) :-
    as_loaded(findall(a(Spec,Arg), argument(Spec, _, _, _, Arg), All)).

/* A value of a wrong type ends the search, also if another declaration of the name would take it. */
current_predicate_option(Spec, Arg, Option) :-
    as_loaded(findall(a(Spec,Arg)-Options,
                      ( argument(Spec, Module, Name, Arity, Arg),
                        findall(Term, ( option_of(Module, Name, Arity, [], Term), named(Term, Option) ),
                                Options) ),
                      All)),
    catch(( member(a(Spec,Arg)-Options, All), member(Term, Options), value(Term, Option) ),
          error(type_error(_, _), _), fail).

check_predicate_option(Spec, Arg, Option) :-
    as_loaded(( argument(Spec, Module, Name, Arity, Arg),
                findall(Term, option_of(Module, Name, Arity, [], Term), Terms) )),
    (   member(Term, Terms), named(Term, Option)
    ->  value(Term, Option)
    ;   existence_error(option, Option)
    ).

/* An option and a declaration that have the same name and number of values. */
named(Term, Option) :- functor(Term, Name, N), functor(Option1, Name, N), \+ Option \= Option1.

/* The values of an option have the types of its declaration, as far as they are known. */
value(Term, Option) :-
    functor(Term, Name, N), functor(Option, Name, N),
    values(1, N, Term, Option).
values(I, N, Term, Option) :-
    (   I > N -> true
    ;   arg(I, Term, Declared), arg(I, Option, Value),
        (   Declared = -Type -> has_mode(output, Value)
        ;   Declared = +Type -> has_mode(input, Value)
        ;   Type = Declared
        ),
        has_type(Type, Value),
        I1 is I+1, values(I1, N, Term, Option)
    ).

/* has_mode/2 and has_type/2 are predicate_option_mode/2 and predicate_option_type/2 of the system.
 * A value that is not known yet is tried when it gets known. */
has_mode(_, Value) :- var(Value), !.
has_mode(output, Value) :- !, uninstantiation_error(Value).
has_mode(input, _).

has_type(Type, Value) :-
    (   var(Value)
    ->  ( get_attr(Value, predicate_options, Types) -> true ; Types = [] ),
        put_attr(Value, predicate_options, [option_type(Type)|Types])
    ;   Type = callable+_ -> must_be(callable, Value)
    ;   Type = list(Of) -> ( list_so_far(Value, Of) -> true ; type_error(list_or_partial_list(Of), Value) )
    ;   Type == list -> ( unfinished(Value, _) -> true ; type_error(list, Value) )
    ;   must_be(Type, Value)
    ).

list_so_far(List, Of) :-
    unfinished(List, Known),
    forall(member(X, Known), catch(is_of_type(Of, X), error(_, _), fail)).

/* unfinished(+List, -Known): Known are the elements of a list whose end may not be known yet. */
unfinished(List, Known) :-
    '$skip_list'(N, List, End),
    (   End == [] -> Known = List
    ;   var(End), length(Known, N), append(Known, _, List), !
    ).

attr_unify_hook(Types, Value) :-
    (   attvar(Value) -> \+ get_attr(Value, predicate_options, _), put_attr(Value, predicate_options, Types)
    ;   var(Value) -> put_attr(Value, predicate_options, Types)
    ;   forall(member(option_type(Type), Types), is_of_type(Type, Value))
    ).

attribute_goals(Value) -->
    { get_attr(Value, predicate_options, Types) },
    type_goals(Types, Value).
type_goals([], _) --> [].
type_goals([option_type(Type)|Types], Value) --> [predicate_option_type(Type, Value)], type_goals(Types, Value).

/* The options of an argument as an ordered list of Name(Type). */
current_predicate_options(Spec, Arg, Options) :-
    there(Spec),
    as_loaded(( each_argument(Spec, Arguments),
                findall(a(Spec,Arg)-Options0,
                        ( member(a(Spec,Arg,Module,Name,Arity), Arguments),
                          findall(Plain, ( option_of(Module, Name, Arity, [], Term),
                                           without_modes(Term, Plain) ), Plains),
                          sort(Plains, Options0), Options0 \== [] ),
                        All) )),
    member(a(Spec,Arg)-Options, All).

/* A predicate that is given must be there, if need be from a library. */
there(Spec) :-
    (   specified(Spec, Module, Name, Arity, true)
    ->  functor(Head, Name, Arity), predicate_property(Module:Head, defined)
    ;   true
    ).

/* The arguments that take options, each once and in order. */
each_argument(Spec, Arguments) :-
    findall(a(Spec,Arg,Module,Name,Arity), argument(Spec, Module, Name, Arity, Arg), All),
    sort(All, Arguments).

without_modes(Term, Plain) :-
    (   compound(Term)
    ->  compound_name_arguments(Term, Name, Types0), without_mode(Types0, Types),
        compound_name_arguments(Plain, Name, Types)
    ;   Plain = Term
    ).
without_mode([], []).
without_mode([Type0|Types0], [Type|Types]) :-
    ( Type0 = -Type -> true ; Type0 = +Type -> true ; Type = Type0 ),
    without_mode(Types0, Types).

/* ----- What was found at run time ----- */

derived_predicate_options(Spec, Arg, Options) :-
    there(Spec),
    as_loaded(( each_argument(Spec, Arguments),
                findall(a(Spec,Arg)-Options0,
                        ( member(a(Spec,Arg,Module,Name,Arity), Arguments),
                          once(derived_argument(Module, _, _, _)), shown(Module, Name, Arity, Options0) ),
                        All) )),
    member(a(Spec,Arg)-Options, All).

shown(Module, Name, Arity, Options) :-
    findall(Option, shown_option(Module, Name, Arity, Option), Options0),
    sort(Options0, Options),
    Options \== [].

/* Options are passed to a predicate that others can call by its name, and those of another one
 * take its place. */
shown_option(Module, Name, Arity, Option) :-
    declaration(Module, Name, Arity, Term),
    (   nonvar(Term), Term = pass_to(Other:Name1/Arity1, Arg)
    ->  table_of(Other, Table),
        once(known(Table, Name1, Arity1, _)),
        (   public(Table, Name1, Arity1) -> Option = pass_to(Table:Name1/Arity1, Arg)
        ;   option_of(Table, Name1, Arity1, [Table:Name1/Arity1-Arg], Passed),
            without_modes(Passed, Option)
        )
    ;   Option = Term
    ).

public(system, _, _) :- !.
public(Module, Name, Arity) :- functor(Head, Name, Arity), predicate_property(Module:Head, exported).

/* Prints the declarations of what a module exports. */
derived_predicate_options(Module) :-
    must_be(atom, Module),
    findall(Name/Arity-Arg-Options,
            ( derived_predicate_options(Module:Name/Arity, Arg, Options0), public(Module, Name, Arity),
              from_module(Options0, Module, Options) ),
            All),
    (   All == [] -> true
    ;   format("~N~n~n% Predicate option declarations for module ~q~n~n", [Module]),
        forall(member(PI-Arg-Options, All), portray_clause((:- predicate_options(PI, Arg, Options))))
    ).

from_module([], _, []).
from_module([Option0|Options0], Module, [Option|Options]) :-
    ( Option0 = pass_to(Module:PI, Arg) -> Option = pass_to(PI, Arg) ; Option = Option0 ),
    from_module(Options0, Module, Options).

/* ----- The calls of a clause ----- */

/* The clauses of the program that is loaded, but not those of the system. */
program_clause(Module, Name, Arity, Clause) :-
    findall(M, ( current_module(M), \+ module_property(M, class(system)) ), Ms), sort(Ms, Modules),
    member(Module, Modules),
    clause_in(Module, Name, Arity, Clause).

clause_in(Module, Name, Arity, Clause) :-
    findall(place(File,Line)-N/A,
            ( current_predicate(_, Module:H), \+ predicate_property(Module:H, imported_from(_)),
              ( predicate_property(Module:H, file(File)), predicate_property(Module:H, line_count(Line))
              -> true ; File = '', Line = 0 ),
              functor(H, N, A) ),
            Places),
    sort(Places, Sorted),
    member(_-Name/Arity, Sorted),
    clause_of(Module, Name, Arity, Clause).

clause_of(Module, Name, Arity, Clause) :-
    functor(Head, Name, Arity),
    catch(nth_clause(Module:Head, _, Clause), error(_, _), fail).

/* clause_parts(+Clause, +Module, +Name, +Arity, -Head, -Body) */
clause_parts(Clause, Module, Name, Arity, Head, Body) :-
    functor(Head, Name, Arity),
    catch(clause(Module:Head, Body, Clause), error(_, _), fail).

/* calls(+Goal, +Module, +Steps, +How, -Call): Call is call(Goal, Module, Steps) for a goal that is
 * called there, with the unifications before it done. Steps leads to it from the body, the last
 * step first: the number of an argument, or or(Number) for one side of a disjunction. How is all,
 * or straight to leave out what only one side of a disjunction does. */
calls(Goal, _, _, _, _) :- \+ callable(Goal), !, fail.
calls(M:Goal, _, Steps, How, Call) :- !, atom(M), calls(Goal, M, [2|Steps], How, Call).
calls((A,B), M, Steps, How, Call) :- !, in_order(A, B, M, Steps, How, Call).
calls((A->B), M, Steps, How, Call) :- !, in_order(A, B, M, Steps, How, Call).
calls((A*->B), M, Steps, How, Call) :- !, in_order(A, B, M, Steps, How, Call).
calls((A;B), M, Steps, How, Call) :- !,
    How == all,
    (   calls(A, M, [or(1)|Steps], How, Call)
    ;   calls(B, M, [or(2)|Steps], How, Call)
    ).
calls(Goal, M, Steps, _, call(Goal,M,Steps)).
calls(Goal, M, Steps, How, Call) :-
    predicate_property(M:Goal, meta_predicate(Meta)),
    functor(Goal, _, Arity), between(1, Arity, I),
    arg(I, Meta, Kind), arg(I, Goal, Inner0),
    inner(Kind, Inner0, Inner),
    calls(Inner, M, [I|Steps], How, Call).

in_order(A, B, M, Steps, How, Call) :-
    (   calls(A, M, [1|Steps], How, Call)
    ;   done(A, How), calls(B, M, [2|Steps], How, Call)
    ).

/* The goal that a predicate makes of such an argument. */
inner(0, Goal, Goal).
inner(^, Goal0, Goal) :- without_bound(Goal0, Goal).
inner(//, Goal0, Goal) :- extended(2, Goal0, Goal).
inner(N, Goal0, Goal) :- integer(N), N > 0, extended(N, Goal0, Goal).

without_bound(Goal0, Goal) :- ( nonvar(Goal0), Goal0 = _^Goal1 -> without_bound(Goal1, Goal) ; Goal = Goal0 ).

extended(N, Goal0, Goal) :-
    nonvar(Goal0),
    (   Goal0 = M:Goal1 -> Goal = M:Goal2, extended(N, Goal1, Goal2)
    ;   callable(Goal0), Goal0 =.. List0, length(More, N), append(List0, More, List), Goal =.. List
    ).

/* What a goal that has succeeded binds. What select_option/3 and meta_options/3 leave is as good
 * as the list they were given if we ask what becomes of it. */
done(Goal, _) :- var(Goal), !.
done(X = Y, _) :- !, unify_with_occurs_check(X, Y).
done((A,B), How) :- !, done(A, How), done(B, How).
done((A->B), How) :- !, done(A, How), done(B, How).
done((A*->B), How) :- !, done(A, How), done(B, How).
done(_:Goal, How) :- !, done(Goal, How).
done(select_option(_, Options, Rest), straight) :- !, same_list(Options, Rest).
done(select_option(_, Options, Rest, _), straight) :- !, same_list(Options, Rest).
done(meta_options(_, Options, Rest), straight) :- !, same_list(Options, Rest).
done(_, _).
same_list(Options, Rest) :- ( var(Options), var(Rest) -> Options = Rest ; true ).

/* A goal and an argument of it that takes options. */
option_argument(call(Goal, Module, _), Home, Name, Arity, Arg) :-
    functor(Goal, Name, Arity),
    takes_options(Name, Arity),
    as_loaded(home(Module, Name, Arity, Home)),
    findall(Arg0, known(Home, Name, Arity, Arg0), Args0), sort(Args0, Args),
    member(Arg, Args), integer(Arg), between(1, Arity, Arg).

takes_options(Name, Arity) :- known(_, Name, Arity, _), !.

/* ----- Checking a program ----- */

check_predicate_options :-
    forall(program_clause(Module, Name, Arity, Clause), check_clause(Clause, Module, Name, Arity)).

check_predicate_options(Spec) :-
    strip_module(Spec, Module, PI), known_indicator(PI, Name, Arity),
    (   as_loaded(home(Module, Name, Arity, Home))
    ->  forall(clause_of(Home, Name, Arity, Clause), check_clause(Clause, Home, Name, Arity))
    ;   true
    ).

/* The first wrong option of a clause is told. */
check_clause(Clause, Module, Name, Arity) :-
    (   clause_parts(Clause, Module, Name, Arity, _, Body),
        calls(Body, Module, [], all, Call),
        option_argument(Call, Home, Name1, Arity1, Arg),
        Call = call(Goal, _, Steps),
        arg(Arg, Goal, Options),
        wrong(Options, Home:Name1/Arity1, Arg, Error, InList)
    ->  (   InList == true, place(Clause, [Arg|Steps], File, Place)
        ->  Where = file_char_count(File, Place)
        ;   Where = clause(Clause)
        ),
        print_message(error, predicate_option_error(Error, Where))
    ;   true
    ).

/* What is wrong with a list of options as far as it is known. */
wrong(Options, _, _, _, _) :- var(Options), !, fail.
wrong(Options, _, _, type_error(list, Options), false) :- \+ unfinished(Options, _), !.
wrong(Options, PI, Arg, Error, true) :- wrong_option(Options, PI, Arg, Error).

wrong_option(Options, _, _, _) :- var(Options), !, fail.
wrong_option([Option|Options], PI, Arg, Error) :-
    (   nonvar(Option),
        catch(( check_predicate_option(PI, Arg, Option), fail ), error(Error0, _), true)
    ->  Error = Error0
    ;   wrong_option(Options, PI, Arg, Error)
    ).

/* Where in its file a part of a clause begins, if it is written there. */
place(Clause, Steps0, File, Place) :-
    catch(clause_info(Clause, File, Layout, _), error(_, _), fail),
    Layout = term_position(_, _, _, _, [_, Body]),
    reverse(Steps0, Steps),
    part(Steps, Body, Part),
    compound(Part), arg(1, Part, Place), integer(Place).

part([], Layout, Layout).
part([Step|Steps], Layout, Part) :-
    ( Step = or(I) -> true ; I = Step ),
    Layout = term_position(_, _, _, _, Parts),
    nth1(I, Parts, Part0),
    part(Steps, Part0, Part).

/* ----- Finding the options of a program ----- */

/* A module that declares options itself has said all there is to say. */
derive_predicate_options :-
    findall(clause(Clause,Module,Name,Arity),
            ( program_clause(Module, Name, Arity, Clause), \+ declared(Module, _, _, _, _) ), Clauses),
    derive(Clauses).

derive(Clauses) :-
    derived_size(Before),
    forall(member(clause(Clause,Module,Name,Arity), Clauses), derive(Clause, Module, Name, Arity)),
    derived_size(After),
    ( After =:= Before -> true ; derive(Clauses) ).

derived_size(N) :- aggregate_all(count, derived_option(_, _, _, _, _), N).

derive(Clause, Module, Name, Arity) :-
    clause_parts(Clause, Module, Name, Arity, Head, Body),
    findall(Arg-Option,
            ( calls(Body, Module, [], straight, Call), processed(Call, Options, Option),
              rest_of(Options, Rest), between(1, Arity, Arg), arg(Arg, Head, Given), Given == Rest ),
            Found),
    forall(member(Arg-Option, Found), assert_predicate_options(Module:Name/Arity, Arg, [Option], _)).

/* The variable that ends a list of options. */
rest_of(Options, Rest) :-
    (   var(Options) -> Rest = Options
    ;   Options = [_|Options1], rest_of(Options1, Rest)
    ).

/* processed(+Call, -Options, -Option): the call takes Option from Options. */
processed(call(Goal, Module, _), Options, Option) :-
    option_access(Goal, Wanted, Options), of_library(Module, Goal), !,
    nonvar(Wanted), functor(Wanted, Name, N), N > 0,
    functor(Option, Name, N), any(N, Option).
processed(Call, Options, pass_to(Home:Name/Arity, Arg)) :-
    option_argument(Call, Home, Name, Arity, Arg),
    Call = call(Goal, _, _), arg(Arg, Goal, Options).

any(N, Option) :- ( N =:= 0 -> true ; arg(N, Option, any), N1 is N-1, any(N1, Option) ).

option_access(option(Option, Options), Option, Options).
option_access(option(Option, Options, _), Option, Options).
option_access(select_option(Option, Options, _), Option, Options).
option_access(select_option(Option, Options, _, _), Option, Options).

of_library(Module, Goal) :-
    predicate_property(Module:Goal, implementation_module(option)).

/* ----- Options that are looked up as elements of a list ----- */

/* Two things are told of a clause: that it looks up an option with a predicate for lists in a
 * list that is used as options as well, and that it puts options before a list that it does not
 * know, for a predicate of the system that takes the last of several options with one name. */
check_raw_option_access :-
    findall(M, current_module(M), Ms), sort(Ms, Modules),
    forall(( member(Module, Modules), clause_in(Module, Name, Arity, Clause) ),
           raw_access(Clause, Module, Name, Arity)).

check_raw_option_access(Spec) :-
    strip_module(Spec, Module, PI),
    (   var(PI) -> check_raw_option_access
    ;   atom(PI) -> forall(clause_in(PI, Name, Arity, Clause), raw_access(Clause, PI, Name, Arity))
    ;   known_indicator(PI, Name, Arity),
        (   as_loaded(home(Module, Name, Arity, Home))
        ->  forall(clause_of(Home, Name, Arity, Clause), raw_access(Clause, Home, Name, Arity))
        ;   true
        )
    ).

raw_access(Clause, Module, Name, Arity) :-
    (   clause_parts(Clause, Module, Name, Arity, Head, Body)
    ->  term_variables(Head-Body, Variables),
        findall(Event, ( calls(Body, Module, [], all, Call), list_event(Call, Variables, Event) ), Events),
        findall(What, told(Events, What), Whats),
        forall(( nth1(I, Whats, What), \+ ( nth1(J, Whats, Same), J < I, Same =@= What ) ),
               print_message(informational, predopts_lint(What, Clause)))
    ;   true
    ).

told(Events, What) :-
    member(Event, Events),
    (   Event = before(PI, Options) -> What = prepend_override(PI, Options)
    ;   Event = access(Goal, Option, Is, Steps),
        member(use(Is1, Steps1), Events), common(Is, Is1), together(Steps, Steps1)
    ->  What = raw_option_access(Goal, Option)
    ).

/* list_event(+Call, +Variables, -Event): what a call does with a variable that is a list. As the
 * variables are bound otherwise in another place, it is known by the places it has among all. */
list_event(Call, Variables, Event) :-
    Call = call(Goal, Module, Steps),
    reverse(Steps, Way),
    (   element_access(Goal, Option, List), var(List), is_option(Option),
        predicate_property(Module:Goal, implementation_module(Home)), of_lists(Home)
    ->  indexes(Variables, 1, List, Is),
        Event = access(Module:Goal, Option, Is, Way)
    ;   options_of_call(Call, Home:Name/Arity, List),
        (   nonvar(List), last_wins(Home, Name, Arity), before(List, Options),
            Event = before(Home:Name/Arity, Options)
        ;   rest_of(List, Rest), indexes(Variables, 1, Rest, Is),
            Event = use(Is, Way)
        )
    ).

options_of_call(call(Goal, Module, _), option:Name/Arity, List) :-
    option_access(Goal, _, Options), of_library(Module, Goal),
    functor(Goal, Name, Arity),
    (   List = Options
    ;   ( Goal = select_option(_, _, List) ; Goal = select_option(_, _, List, _) )
    ).
options_of_call(Call, Home:Name/Arity, List) :-
    option_argument(Call, Home, Name, Arity, Arg),
    Call = call(Goal, _, _), arg(Arg, Goal, List).

/* memberchk/2 belongs to the system, the others to the library. */
of_lists(lists).
of_lists(system).
element_access(memberchk(Option, List), Option, List).
element_access(member(Option, List), Option, List).
element_access(select(Option, List, _), Option, List).
element_access(selectchk(Option, List, _), Option, List).

is_option(Option) :- compound(Option), ( Option = (_=_) -> true ; functor(Option, _, 1) ).

/* The known elements of a list with an unknown end. */
before(List, Options) :-
    ( var(List) -> Options = [] ; List = [X|List1], Options = [X|Options1], before(List1, Options1) ).

indexes([], _, _, []).
indexes([V|Vs], I, X, Is) :-
    ( V == X -> Is = [I|Is1] ; Is = Is1 ), I1 is I+1, indexes(Vs, I1, X, Is1).

common(Is, Js) :- member(I, Is), memberchk(I, Js), !.

/* Two places in a clause that are not on different sides of a disjunction. */
together([Step|Steps], [Step1|Steps1]) :- !,
    (   Step == Step1 -> together(Steps, Steps1)
    ;   \+ ( Step = or(_), Step1 = or(_) )
    ).
together(_, _).

last_wins(system, Name, Arity) :- last_wins(Name, Arity).
last_wins(open, 4).
last_wins(close, 2).
last_wins(write_term, 2).
last_wins(write_term, 3).
last_wins(write_size, 4).
last_wins(read_clause, 3).
last_wins(read_term, 2).
last_wins(read_term, 3).
last_wins(numbervars, 4).
last_wins(create_prolog_flag, 3).
last_wins(wildcard_match, 3).
last_wins(locale_create, 3).
last_wins(prolog_listen, 3).
last_wins(thread_create, 3).
last_wins(thread_send_message, 3).
last_wins(thread_get_message, 3).
last_wins(thread_wait, 2).
last_wins(thread_update, 2).
last_wins(message_queue_create, 2).
last_wins(mutex_create, 2).

/* ----- Messages ----- */

:- multifile prolog:message//1.
prolog:message(predicate_option_error(Formal, Where)) -->
    where(Where),
    '$messages':translate_message(error(Formal, _)).
prolog:message(predopts_lint(What, Clause)) -->
    where(clause(Clause)),
    lint(What).

where(file_char_count(File, Count)) -->
    { catch(line_of(File, Count, Line, Column), error(_, _), fail) }, !,
    [ url(File:Line:Column), ': ' ].
where(file_char_count(File, _)) --> [ url(File), ': ' ].
where(clause(Clause)) -->
    (   { clause_property(Clause, file(File)), clause_property(Clause, line_count(Line)) }
    ->  [ url(File:Line), ': ' ]
    ;   { clause_name(Clause, Name) }, [ '~w: '-[Name] ]
    ).

/* The place of the character before the one at Count. */
line_of(File, Count, Line, Column) :-
    Before is max(0, Count-1),
    setup_call_cleanup(open(File, read, In),
                       ( skip_characters(Before, In), line_count(In, Line), line_position(In, Column) ),
                       close(In)).
skip_characters(N, In) :- ( N =:= 0 -> true ; get_char(In, _), N1 is N-1, skip_characters(N1, In) ).

lint(raw_option_access(Goal, Option)) -->
    [ 'raw option access ~q on an option list; prefer option/2'-[Option], nl,
      '    in ~q'-[Goal] ].
lint(prepend_override(PI, Options)) -->
    [ 'option(s) ~q prepended to rightmost-wins predicate ~q;'-[Options, PI], nl,
      '    a duplicate in the list tail overrides them - '-[],
      'append or use merge_options/3'-[] ].

/* ----- The predicates of the system ----- */

/* Those that are there. */
system_options(system, Name, Arity, Arg, Options) :-
    takes(Name, Arity, Arg, Options0),
    functor(Head, Name, Arity),
    predicate_property(system:Head, visible),
    (   Options0 = and(More, Base) -> group(Base, Options1), append(More, Options1, Options)
    ;   atom(Options0) -> group(Options0, Options)
    ;   Options = Options0
    ).

takes(open, 4, 4,
      [ type(oneof([text,binary])), alias(atom), encoding(encoding),
        encoding_errors(oneof([warning,error])), newline(oneof([dos,posix,detect])), bom(boolean),
        create(list(atom)), eof_action(oneof([eof_code,error,reset])),
        buffer(oneof([full,line,false])), close_on_abort(boolean), close_on_exec(boolean),
        lock(oneof([none,read,shared,write,exclusive])), reposition(boolean), wait(boolean),
        locale(any), unicode_atoms(oneof([accept,nfc,error,reject])) ]).
takes(write_term, 3, 3, write).
takes(write_term, 2, 2, write).
takes(write_size, 4, 4, and([max_width(nonneg), max_height(nonneg)], write)).
takes(read_clause, 3, 3,
      [ syntax_errors(oneof([error,fail,quiet,dec10])), process_comment(boolean),
        term_position(-any), subterm_positions(-any), variable_names(-list), comments(-list),
        blob(oneof([error,dead,resolve])), unicode_atoms(oneof([accept,nfc,error,reject])),
        var_prefix(char) ]).
takes(read_term, 3, 3, read).
takes(read_term, 2, 2, read).
takes(numbervars, 4, 4,
      [ functor_name(atom), attvar(oneof([skip,bind,error])), singletons(boolean) ]).
takes(absolute_file_name, 3, 3,
      [ extensions(list(atom)), relative_to(atom),
        access(oneof([read,write,append,execute,exist,none])),
        file_type(oneof([txt,prolog,source,qlf,executable,directory])),
        file_errors(oneof([fail,error])), solutions(oneof([first,all])), expand(boolean),
        wasm(boolean) ]).
takes(load_files, 2, 2,
      [ autoload(boolean), check_script(boolean), derived_from(atom), dialect(atom),
        encoding(encoding), expand(boolean), format(oneof([source,qlf])),
        if(oneof([true,changed,not_loaded])), imports(any), modified(float), module(atom),
        must_be_module(boolean), optimise(boolean), qcompile(oneof([never,auto,large,part])),
        redefine_module(oneof([false,true,ask])), reexport(boolean), sandboxed(boolean),
        scope_settings(boolean), silent(boolean), stream(any) ]).
takes(qcompile, 2, 2, [pass_to(system:load_files/2, 2)]).
takes(close, 2, 2, [force(boolean)]).
takes(create_prolog_flag, 3, 3,
      [ access(oneof([read_write,read_only])),
        type((oneof([boolean,atom,integer,float,term]) ; compound(oneof(list(atom))))),
        keep(boolean), warn_not_accessed(boolean), local(boolean), shared(boolean) ]).
takes(thread_create, 3, 3,
      [ alias(atom), at_exit(callable), debug(boolean), detached(boolean), inherit_from(any),
        class(atom), affinity(list(integer)), queue_max_size(nonneg), stack_limit(nonneg),
        c_stack(nonneg) ]).
takes(message_queue_create, 2, 2, [alias(atom), max_size(nonneg)]).
takes(mutex_create, 2, 2, [alias(atom)]).
takes(thread_send_message, 3, 3, waiting).
takes(thread_get_message, 3, 3, waiting).
takes(thread_wait, 2, 2,
      and([ wait_preds(any), db(boolean), modified(-any), retry_every(number), module(atom),
            deadline(number), timeout(number) ], signalled)).
takes(thread_update, 2, 2, [notify(oneof([broadcast,signal])), module(atom)]).
takes(locale_create, 3, 3,
      [ alias(atom), decimal_point(atom), thousands_sep(atom), grouping(list(any)) ]).
takes(term_string, 3, 3, [pass_to(system:write_term/3, 3), pass_to(system:read_term/3, 3)]).
takes(wildcard_match, 3, 3, [case_sensitive(boolean)]).
takes(dynamic, 2, 2,
      [ incremental(boolean), abstract(between(0,0)), thread(oneof([local,shared])),
        multifile(boolean), discontiguous(boolean), volatile(boolean) ]).
takes(prolog_listen, 3, 3, [as(oneof([first,last])), name(atom)]).
takes(attach_packs, 2, 2,
      [ search(oneof([first,last])), duplicate(oneof([warning,keep,replace])), replace(boolean) ]).
takes(transaction, 2, 2, [bulk(boolean)]).
takes(engine_create, 4, 4, [stack_limit(nonneg), alias(atom), inherit_from(any)]).

group(write,
      [ attributes(oneof([ignore,dots,write,portray])), back_quotes(oneof([codes,chars,string,symbol_char])),
        backquoted_string(boolean), blobs(oneof([portray])), brace_terms(boolean),
        character_escapes(boolean), character_escapes_unicode(boolean), cycles(boolean),
        dotlists(boolean), float_format(atom), fullstop(boolean), ignore_ops(boolean),
        integer_format(atom), max_depth(nonneg), max_text(nonneg), module(atom), nl(boolean),
        no_lists(boolean), numbervars(boolean), partial(boolean), pattern_syntax_solo(boolean),
        portable(boolean), portray(boolean), portrayed(boolean), portray_goal(callable+2),
        priority(between(0,1200)), quote_non_ascii(boolean), quoted(boolean),
        spacing(oneof([standard,next_argument])), truncated(-boolean), variable_names(list) ]).
group(read,
      [ backquoted_string(boolean), back_quotes(oneof([codes,chars,string,symbol_char])),
        character_escapes(boolean), comments(-any), cycles(boolean), dotlists(boolean),
        double_quotes(boolean), module(atom), singletons(-list),
        syntax_errors(oneof([error,fail,quiet,dec10])), subterm_positions(-any),
        term_position(-any), var_prefix((char;boolean)), variables(-list), variable_names(-list),
        quasi_quotations(any), blob(oneof([error,dead,resolve])),
        unicode_atoms(oneof([accept,nfc,error,reject])) ]).
group(waiting, [ timeout(number), deadline(number), signals(any) ]).
group(signalled, [ signals((bool;number)) ]).
