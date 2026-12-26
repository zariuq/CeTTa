/* Slips in the name of a predicate. If a predicate with nearly the same name is
 * known, the user is asked whether it is meant. A query that calls one that does
 * not exist is not run before. */
:- module(system_corrections, ['$corrected_query'/4, '$find_predicate'/2, '$confirmed'/1]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- meta_predicate '$find_predicate'(:, -).

/* '$corrected_query'(+Goal, +Module, +Names, -Goal1): Goal1 is Goal with the
 * predicates that the user agrees to. It fails if a predicate exists only with
 * other arities. */
'$corrected_query'(Goal, Module, Names, Goal1) :- corrected(Goal, Module, Module, Names, Goal1).

/* corrected(+Goal, +Module, +Typed, +Names, -Goal1): Typed is the module of the
 * whole query. */
corrected(Goal, _, _, _, Goal) :- var(Goal), !.
corrected(Module:Goal, _, Typed, Names, Goal2) :- !,
    (   var(Module) -> Goal2 = Module:Goal
    ;   atom(Module)
    ->  corrected(Goal, Module, Typed, Names, Goal1),
        (   nonvar(Goal1), Goal1 = _:_ -> Goal2 = Goal1 ; Goal2 = Module:Goal1   )
    ;   throw(error(type_error(module, Module), _))
    ).
corrected(Goal, _, _, _, Goal) :- \+ callable(Goal), !.
corrected(Variables^Goal, Module, Typed, Names, Variables^Goal1) :- !,
    corrected(Goal, Module, Typed, Names, Goal1).
corrected(Goal, Module, Typed, Names, Goal1) :-
    (   known(Module, Goal) -> Goal0 = Goal, In = Module
    ;   findall(Other, dwim_predicate(Module:Goal, Other), Others),
        (   Others == []
        ->  functor(Goal, Name, Arity),
            (   Module \== Typed -> PI = Module:Name/Arity, Context = context(toplevel, Text0)
            ;   PI = Name/Arity,
                (   of_a_file(Goal) -> true ; Context = context(toplevel, Text0)   )
            ),
            Text0 = 'DWIM could not correct goal',
            throw(error(existence_error(procedure, PI), Context))
        ;   member(From:Head, Others), same_arity(Goal, Head)
        ->  functor(Head, Name, _), Goal =.. [_|Arguments], New =.. [Name|Arguments],
            (   known(Module, New) -> Shown = New, In0 = Module ; Shown = From:New, In0 = From   ),
            goal_text(Shown, Names, Text),
            print_message(query, dwim_correct(Text)),
            (   '$confirmed'(yes) -> Goal0 = New, In = In0 ; Goal0 = Goal, In = Module   )
        ;   print_message(error, dwim_undefined(Module:Goal, Others)),
            fail
        )
    ),
    corrected_arguments(Goal0, In, Typed, Names, Goal2),
    (   In == Module -> Goal1 = Goal2 ; Goal1 = In:Goal2   ).

/* A rule or a directive is no misspelt goal. The message says where it belongs. */
of_a_file((_ :- _)).
of_a_file((:- _)).
of_a_file((?- _)).

same_arity(Goal, Head) :- functor(Goal, _, Arity), functor(Head, _, Arity).

/* A module can be told to take unknown predicates for false. */
known(Module, Goal) :-
    (   predicate_property(Module:Goal, defined) -> true
    ;   catch(current_prolog_flag(Module:unknown, How), _, fail), How \== error
    ).

corrected_arguments(Goal, Module, Typed, Names, Goal1) :-
    (   compound(Goal), functor(Goal, Name, _), Name \== call,
        predicate_property(Module:Goal, meta_predicate(Head))
    ->  Goal =.. [_|Arguments], Head =.. [_|Specs],
        maplist(corrected_argument(Module, Typed, Names), Specs, Arguments, Arguments1),
        Goal1 =.. [Name|Arguments1]
    ;   Goal1 = Goal
    ).

corrected_argument(Module, Typed, Names, Spec, Argument, Argument1) :-
    (   Spec == 0 -> corrected(Argument, Module, Typed, Names, Argument1) ; Argument1 = Argument   ).

goal_text(Goal, Names, Text) :-
    copy_term(Goal-Names, Goal1-Names1, _),
    maplist(named, Names1),
    term_variables(Goal1, Others),
    maplist(=('$VAR'('_')), Others),
    format(string(Text), '~W', [Goal1, [quoted(true), numbervars(true)]]).

named(Name=Variable) :- ( var(Variable) -> Variable = '$VAR'(Name) ; true ).

/* '$find_predicate'(:Spec, -Predicates): the predicates that Spec means, as
 * Module:Name/Arity with the module where they are defined. Spec is a name,
 * Name/Arity, Name//Arity or a goal. Without a module or with user it is looked for
 * in every module. A predicate of a library that is not loaded has no module yet. */
'$find_predicate'(Spec, Predicates) :-
    strip_module(Spec, Module0, Plain0),
    (   nonvar(Plain0), Plain0 = Module1:Plain
    ->  ( var(Module1) -> true ; not_found(Plain0) )
    ;   Plain = Plain0, ( Module0 == user -> true ; Module = Module0 )
    ),
    named(Plain, Name, Arity),
    (   ( var(Name) ; atom(Name) ), ( var(Arity) ; integer(Arity) ),
        (   defined(Module, Name, Arity, Found) -> true
        ;   findall(Name/Arity, '$in_library'(Name, Arity, _), [One|More]) -> sort([One|More], Found)
        ;   atom(Name), meant(Module, Name, Arity, Name1, Arity1) -> defined(Module, Name1, Arity1, Found)
        )
    ->  Predicates = Found
    ;   var(Module) -> not_found(Plain)
    ;   not_found(Module:Plain)
    ).

named(Plain, Name, Arity) :-
    (   var(Plain) -> true
    ;   Plain = Name0/Arity0 -> Name = Name0, Arity = Arity0
    ;   Plain = Name0//Arity0
    ->  Name = Name0, ( integer(Arity0) -> Arity is Arity0+2 ; Arity = Arity0 )
    ;   callable(Plain), Plain \== []
    ->  functor(Plain, Name, Arity0), ( atom(Plain) -> true ; Arity = Arity0 )
    ;   throw(error(type_error(predicate_indicator, Plain), _))
    ).

not_found(Spec) :-
    throw(error(existence_error(procedure, Spec),
                context(toplevel, 'DWIM could not correct goal'))).

/* Only what is defined in the module itself or imported into it. */
defined(Module, Name, Arity, Found) :-
    findall(Home:Name/Arity,
            ( visible(Module, Name, Arity, Head), home(Module:Head, Home) ),
            [One|More]),
    sort([One|More], Found).

visible(Module, Name, Arity, Head) :-
    current_predicate(Name, Module:Head), Name \== (:), functor(Head, _, Arity).

home(Head, Home) :-
    (   predicate_property(Head, built_in) -> Home = system
    ;   predicate_property(Head, implementation_module(Home)), !
    ).

/* meant(+Module, +Name, +Arity, -Name1, -Arity1): the user agrees to Name1. A
 * number of arguments that is given may also be wrong by one. */
meant(Module, Name, Arity, Name1, Arity1) :-
    findall(Order-Plain,
            ( visible(Module, Near, N, _),
              ( Near == Name -> Order = 0 ; dwim_match(Name, Near), Order = 1 ),
              ( sub_atom(Near, 0, _, _, $) -> current_prolog_flag(access_level, system) ; true ),
              ( var(Arity) -> Plain = Near ; abs(N-Arity) =< 1, Plain = Near/N ) ),
            Found),
    sort(Found, Sorted),
    member(_-Meant, Sorted),
    (   var(Module) -> Shown = Meant ; Shown = Module:Meant   ),
    print_message(query, dwim_correct(Shown)),
    catch('$confirmed'(yes), error(type_error(character_code, _), _), fail), !,
    (   var(Arity) -> Name1 = Meant ; Meant = Name1/Arity1   ).

/* '$confirmed'(-Answer): yes or no, from one key. The sixth key that says
 * neither means no. */
'$confirmed'(Answer) :- asked(6, Given), Answer = Given.

asked(0, no) :- !.
asked(Tries, Answer) :-
    get_single_char(Code),
    char_code(Char, Code),
    (   says(Answer0, Chars), memberchk(Char, Chars)
    ->  Answer = Answer0,
        print_message(query, if_tty([Answer-[]]))
    ;   print_message(help, query(confirm)),
        Tries1 is Tries-1,
        asked(Tries1, Answer)
    ).

says(yes, [y, 'Y', ' ', '\r', '\n']).
says(no, [n, 'N']).
