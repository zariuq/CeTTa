/* Messages are terms. A term is translated into a list of line elements. The
 * hooks of the program can take these over. Otherwise they are printed, every
 * line behind the prefix of the kind of the message. */
:- module('$messages', [print_message/2, print_message_lines/3, message_to_string/2,
                        translate_message//1, '$definition'//1, (version)/0, (version)/1]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- multifile prolog:message//1, prolog:error_message//1, prolog:message_context//1,
             prolog:message_location//1, prolog:deprecated//1,
             prolog:message//2, prolog:error_message//2, prolog:message_context//2,
             prolog:message_location//2, prolog:deprecated//2, prolog:message_action/2,
             prolog:message_prefix_hook/2, prolog:message_line_element/2.
:- dynamic version_message/1.
:- public predicate_reference//1, swi_location//1, prolog_message//1, term_message//1,
          current_theme/1.

print_message(Kind, Term) :-
    (   var(Kind) -> instantiation_error(Kind)
    ;   ( atom(Kind) ; Kind == [] ; Kind = debug(_) ) -> true
    ;   type_error(atom, Kind)
    ),
    phrase(translate_message(Term), Lines),
    (   taken_over(Term, Kind, Lines) -> true
    ;   printed(Kind, Lines)
    ).

taken_over(Term, Kind, _) :- prolog:message_action(Term, Kind), fail.
taken_over(Term, Kind, Lines) :- user:thread_message_hook(Term, Kind, Lines), !.
taken_over(Term, Kind, Lines) :- user:message_hook(Term, Kind, Lines), !.

printed(silent, _) :- !.
printed(Kind, _) :- mutable(Kind), current_prolog_flag(verbose, silent), !.
printed(Kind, Lines) :-
    '$count_message'(Kind),
    flush_output(user_output),  % what the program wrote before it comes first
    (   Lines == [] -> true
    ;   property(Kind, stream(Stream)) -> print_message_lines(Stream, kind(Kind), Lines)
    ;   Kind == query -> print_message_lines(user_output, kind(Kind), Lines)
    ;   print_message_lines(user_error, kind(Kind), Lines)
    ),
    (   property(Kind, wait(Seconds)) -> sleep(Seconds) ; true   ),
    (   stops(Kind, Flag), current_prolog_flag(Flag, halt) -> halt(1) ; true   ).

mutable(informational).
mutable(banner).
stops(error, on_error).
stops(warning, on_warning).

property(Kind, Property) :- user:message_property(Kind, Property), !.

message_to_string(Term, String) :-
    phrase(translate_message(Term), Lines),
    with_output_to(string(Text), print_message_lines(current_output, '', Lines)),
    (   string_concat(Line, "\n", Text) -> String = Line ; String = Text   ).

version :-
    print_message(banner, version(cetta)),
    forall(version_message(Term), print_message(banner, Term)).

version(Term) :-
    (   clause(version_message(Known), true), Known =@= Term -> true
    ;   assertz(version_message(Term))
    ).

/* Printing. A line ends before the next one or with the message, so that the
 * prefix of a line comes only if there is something to print in it. */
print_message_lines(Stream, Prefix, Lines) :-
    (   var(Lines) -> instantiation_error(Lines) ; is_list(Lines)   ),
    (   var(Stream) -> instantiation_error(Stream) ; true   ),
    prefixes(Prefix, Lines, First, Next, Kind),
    with_colors(Stream),
    elements(Lines, First, Next, Context, Elements, Rest),
    (   nonvar(Kind)
    ->  class(Kind, Class), All = [begin(Class, Context)|Elements], Rest = [end(Context)]
    ;   All = Elements, Rest = []
    ),
    put_elements(All, Stream).

/* What a prompt says of an answer has the class of this answer. */
class(query, Class) :- nb_current('$answer_class', Class), !.
class(Kind, Kind).

/* On a terminal a library gives messages their colours. */
with_colors(Stream) :-
    (   current_prolog_flag(color_term, true), \+ current_module(ansi_term),
        stream_property(Stream, tty(true))
    ->  catch(use_module(library(ansi_term), []), error(_, _), true)
    ;   true
    ).

elements([at_same_line|Lines], _, Next, Context, Elements, Rest) :- !,
    line(Lines, Next, Context, Elements, Rest).
elements(Lines, First, Next, Context, [prefix(First)|Elements], Rest) :-
    line(Lines, Next, Context, Elements, Rest).

line([], _, _, [nl|Rest], Rest).
line([X|Lines], Next, Context, Elements, Rest) :-
    (   X == nl
    ->  (   Lines == [] -> Elements = [nl(Context)|Rest]
        ;   Elements = [nl(Context), prefix(Next)|More],
            line(Lines, Next, Context, More, Rest)
        )
    ;   X == flush, Lines == []
    ->  Elements = [flush(Context)|Rest]
    ;   in_context(X, Context, Element),
        Elements = [Element|More],
        line(Lines, Next, Context, More, Rest)
    ).

in_context(X, _, X) :- var(X), !.
in_context(eol, Context, eol(Context)) :- !.
in_context(ansi(Class, Format, Args), Context, ansi(Class, Format, Args, Context)) :- !.
in_context(url(Place, Label), Context, url(Place, Label1)) :- !, in_context(Label, Context, Label1).
in_context(X, _, X).

put_elements([], _).
put_elements([X|Elements], Stream) :-
    (   prolog:message_line_element(Stream, X) -> true ; put_element(X, Stream)   ),
    put_elements(Elements, Stream).

put_element(X, Stream) :- var(X), !, formatted(Stream, X, []).
put_element(Format-Args, Stream) :- !, formatted(Stream, Format, Args).
put_element(ansi(_, Format, Args, _), Stream) :- !, formatted(Stream, Format, Args).
put_element(ansi(_, Format, Args), Stream) :- !, formatted(Stream, Format, Args).
put_element(prefix(Prefix), Stream) :- !,
    (   nonvar(Prefix), Prefix = Format-Args -> true ; Format = Prefix, Args = []   ),
    formatted(Stream, Format, Args).
put_element(nl, Stream) :- !, nl(Stream).
put_element(nl(_), Stream) :- !, nl(Stream).
put_element(flush(_), Stream) :- !, flush_output(Stream).
put_element(eol(_), _) :- !.
put_element(begin(_, _), _) :- !.
put_element(end(_), _) :- !.
put_element(url(Place), Stream) :- !, put_place(Place, Stream).
put_element(url(_, Label), Stream) :- !, put_element(Label, Stream).
put_element(Format, Stream) :- formatted(Stream, Format, []).

put_place(Place, Stream) :-
    (   nonvar(Place), Place = File:Line:Column
    ->  format(Stream, '~w:~w:~w', [File, Line, Column])
    ;   nonvar(Place), Place = File:Line
    ->  format(Stream, '~w:~w', [File, Line])
    ;   format(Stream, '~w', [Place])
    ).

/* What is wrong with one element does not hide the others. */
formatted(Stream, Format, Args) :-
    catch(format(Stream, Format, Args), Ball, true),
    (   var(Ball) -> true
    ;   ( Ball = error(Reason, _) -> true ; Reason = Ball ),
        format(Stream, '~N    [[ EXCEPTION while printing message ~q~n       \c
                        with arguments ~p:~n       raised: ~p~n    ]]~n',
               [Format, Args, Reason])
    ).

/* prefixes(+Prefix, +Lines, -First, -Next, -Kind): the formats of the prefix
 * of the first line and of the other ones. */
prefixes(Prefix, Lines, First, Next, Kind) :-
    (   var(Prefix) -> instantiation_error(Prefix)
    ;   Prefix = kind(Kind) -> kind_prefixes(Kind, Lines, First, Next)
    ;   First = Prefix, Next = Prefix
    ).

kind_prefixes(Kind, _, Prefix, Prefix) :- property(Kind, prefix(Prefix)), !.
kind_prefixes(Kind, Lines, First, Next) :-
    ( property(Kind, tag(Tag)) -> true ; tag(Kind, Tag) ), !,
    (   \+ own_place(Lines), source_location(File, Line)
    ->  (   property(Kind, location_prefix(File:Line, First, Next)) -> true
        ;   First = '~N~w: ~w:~d:~n~w:    '-[Tag, File, Line, Tag],
            Next = '~N~w:    '-[Tag]
        )
    ;   message_context(Context),
        format_text('~~N~w: ~w', [Tag, Context], First), Next = First
    ).
kind_prefixes(Kind, _, Prefix, Prefix) :-
    (   ( Kind == informational ; Kind == information ) -> Prefix = '~N% '
    ;   Kind = debug(_) -> message_context(Context), format_text('~~N% ~w', [Context], Prefix)
    ;   Prefix = '~N'
    ).

tag(error, 'ERROR').
tag(warning, 'Warning').

/* The prefix is a format itself. */
format_text(Format, Args, Text) :-
    maplist(doubled_tildes, Args, Plain),
    format(string(Text), Format, Plain).

doubled_tildes(X, Y) :-
    atomic_list_concat(Parts, '~', X),
    atomic_list_concat(Parts, '~~', Y).

own_place([First|_]) :-
    nonvar(First),
    ( First = url(_) ; First = Format-_, Format == 'Stream ~w:~d:~d ' ), !.

/* The flag tells what else belongs to the prefix. The name of the main thread says
 * nothing. */
message_context(Context) :-
    (   current_prolog_flag(message_context, List), is_list(List) -> true ; List = []   ),
    findall(Part, ( member(X, List), context_part(X, Part) ), Parts),
    atomic_list_concat(Parts, Context).

context_part(X, Part) :-
    (   prolog:message_prefix_hook(X, Text) -> true
    ;   X == thread -> thread_self(Me), Me \== main, thread_name(Me, Name), atomic_list_concat(['[Thread ', Name, ']'], Text)
    ;   X == time -> now('%T.%3f', Text)
    ;   nonvar(X), X = time(Format), now(Format, Text)
    ),
    atomic_concat(Text, ' ', Part).

thread_name(Thread, Name) :- ( thread_property(Thread, alias(Name)) -> true ; thread_property(Thread, id(Name)) -> true ; Name = Thread ).

now(Format, Text) :-
    get_time(Stamp),
    format_time(string(Text), Format, Stamp).

atomic_concat(X, Y, Z) :- atomic_list_concat([X, Y], Z).

/* Translation. The program's own text comes first. */
translate_message(Term) --> { var(Term) }, !, unknown(Term).
translate_message(Term) --> supplied(message, Term), !.
translate_message(Term) --> message(Term), !.
translate_message(Term) --> '$prompt_message'(Term), !.
translate_message(Term) --> unknown(Term).

unknown(Term) --> [ 'Unknown message: ~p'-[Term] ].

/* What a hook of the program says of X. One that has the language as another argument
 * is asked first, for each language that the user may read. */
supplied(Hook, X) --> { language(Language) }, call(prolog:Hook, Language, X), !.
supplied(Hook, X) --> call(prolog:Hook, X), !.

/* The languages that the user reads: nl_NL, nl and then en, which is for everybody. */
language(Language) :-
    current_prolog_flag(message_language, Flag),
    (   Flag == default -> '$message_language'(Name) ; Name = Flag   ),
    Name \== 'C',
    atomic_list_concat(Parts, -, Name), atomic_list_concat(Parts, '_', Whole),
    less_special(Whole, Language).
language(en).

less_special(Language, Language).
less_special(Special, Language) :-
    atomic_list_concat(Parts, '_', Special), append(Front, [_], Parts), Front \== [],
    atomic_list_concat(Front, '_', Whole), less_special(Whole, Language).

/* Parts of messages by the names that the libraries of SWI-Prolog use. */
swi_location(Context) --> place(Context), caller(_, Context).

prolog_message(Term) -->
    { nonvar(Term), \+ ( Term = error(_, _) ; Term = format(_, _) ; Term = unwind(_) ) },
    message(Term).

term_message(Term) --> error_text(Term).

current_theme(Theme) :- '$current_theme'(Theme).

message(error(Formal, Context)) -->
    { nonvar(Formal) }, !,
    place(Context), caller(Formal, Context), error_text(Formal), remark(Context).
message(format(Format, Args)) --> [ Format-Args ].
message(abnormal_thread_completion(Goal, exception(Ball))) --> !,
    [ 'Thread running "~p" died on exception: '-[Goal] ], translate_message(Ball).
message(abnormal_thread_completion(Goal, fail)) -->
    [ 'Thread running "~p" died due to failure'-[Goal] ].
message(goal_at_thread_exit(Ball)) -->
    [ 'A goal at the end of a thread raised an exception: ' ], translate_message(Ball).
message(goal_failed(What, Goal)) --> [ 'Goal (~w) failed: ~p'-[What, Goal] ].
message(no_current_module(Module)) --> [ '~w is not a current module (created)'-[Module] ].
message(unknown_option(Kind, Option)) --> [ 'Unknown ~w option: ~p'-[Kind,Option] ].
message(deprecated(What)) --> supplied(deprecated, What), !.
message(ambiguous_stream_pair(Pair)) --> [ 'Ambiguous operation on stream pair ~p'-[Pair] ].
message(autoload(disabled(Count))) --> [ 'Disabled autoloading (loaded ~D files)'-[Count] ].
message(init_goal_failed(What, @(Goal, At))) -->
    [ url(At) ],
    (   { What == failed } -> [ ': ~p: false'-[Goal] ]
    ;   [ ': ~p '-[Goal] ], translate_message(What)
    ).
message(initialization_failure(Goal, At)) -->
    (   { At == (-) } -> [ 'Initialization goal failed: ~p'-[Goal] ]
    ;   [ url(At), ': Initialization goal failed' ]
    ).
message(initialization_error(Goal, Ball, At)) -->
    (   { At == (-) } -> [ 'Initialization goal ~p raised exception:'-[Goal], nl ]
    ;   [ url(At), ': Initialization goal raised exception:', nl ]
    ),
    translate_message(Ball).
message(unhandled_exception(Ball)) --> { nonvar(Ball) }, !,
    [ 'Unhandled exception: ' ], translate_message(Ball).
message(initialization_exception(Ball)) -->
    [ 'Prolog initialisation failed:', nl ], translate_message(Ball).
message(unwind(Term)) --> unwinding(Term).
message(singletons(_, Names)) --> [ 'Singleton variables: ~w'-[Names] ].
message(compiler_warnings(_, Warnings)) -->
    { nb_current('$variable_names', Names) -> true ; Names = [] },
    { copy_term(Warnings-Names, Shown-Names1), maplist(by_name, Names1) },
    oddities(Shown).
message(cannot_redefine_comma) --> [ 'Full stop in clause-body?  Cannot redefine ,/2' ].
message(discontiguous(PI, Current)) -->
    [ 'Clauses of ' ], predicate_reference(PI), [ ' are not together in the source-file', nl ],
    [ 'Current predicate: ' ], predicate_reference(Current), [ nl ],
    [ 'Use ', ansi(code, ':- discontiguous ~p.', [PI]), ' to suppress this message' ].
message(redefined_procedure(Kind, PI)) -->
    [ 'Redefined ~w procedure '-[Kind] ], predicate_reference(PI),
    place_of(PI, 'Previously defined at ').
message(import_private(Into, PI)) -->
    [ 'import/1: ' ], predicate_reference(PI),
    [ ' is not exported (still imported into ~q)'-[Into] ].
message(unknown_in_module_user) -->
    [ 'Using a non-error value for unknown in the global module', nl,
      'causes most of the development environment to stop working.', nl,
      'Please use :- dynamic or limit usage of unknown to a module.', nl,
      'See https://www.swi-prolog.org/howto/database.html' ].
message(ignored_weak_import(Into, From:PI)) -->
    [ 'Local definition of ', ansi(code, '~q', [Into:PI]),
      ' overrides weak import from ~q'-[From] ].
message(no_exported_op(Module, Operator)) -->
    [ 'Operator ~q:~q is not exported (still defined)'-[Module, Operator] ].
message(undefined_export(Module, PI)) -->
    [ 'Exported procedure ', ansi(code, '~q', [Module:PI]), ' is not defined' ].
message(prolog_flag_invalid_preset(Flag, Value, _, Default)) -->
    [ 'Prolog flag ', ansi(code, '~q', [Flag]),
      ' has been (re-)created with a type that is incompatible with its value.', nl,
      'Value updated from ', ansi(code, '~p', [Value]), ' to default (',
      ansi(code, '~p', [Default]), ')' ].
message(version(cetta)) --> [ 'CeTTa Prolog, with the predicates of SWI-Prolog ' ], message(version).
message(version) -->
    { current_prolog_flag(version_data, swi(Major, Minor, Patch, _)) },
    [ '~w.~w.~w'-[Major, Minor, Patch] ].
message(decl_no_effect(Declaration)) -->
    [ 'Deprecated declaration has no effect: ~p'-[Declaration] ].
message(halt) --> [ halt ].
message(assertion_failed(Goal)) --> [ 'Assertion failed: ~p'-[Goal] ].

/* What is odd about a clause. A test is only shown by the names of its variables. */
by_name(Name='$VAR'(Name)).
oddities([]) --> [].
oddities([Odd|Odds]) --> oddity(Odd), ( { Odds == [] } -> [] ; [ nl ] ), oddities(Odds).
oddity(multiton(X)) --> [ 'Singleton-marked variable appears more than once: ~W'-[X,[numbervars(true)]] ].
oddity(branch_singleton(X)) --> [ 'Singleton variable in branch: ~W'-[X,[numbervars(true)]] ].
oddity(negation_singleton(X)) --> [ 'Singleton variable in \\+: ~W'-[X,[numbervars(true)]] ].
oddity(unbalanced_var(X)) --> [ 'Variable not introduced in all branches: ~W'-[X,[numbervars(true)]] ].
oddity(always(Truth, Test, X)) --> { Goal =.. [Test,X] }, known_test(Truth, Goal).
oddity(eq_vv(X, Y)) --> { X == Y -> Truth = true ; Truth = false }, known_test(Truth, X==Y).
oddity(neq_vv(X, Y)) --> { X == Y -> Truth = false ; Truth = true }, known_test(Truth, X\==Y).
oddity(eq_singleton(X, Y)) --> known_test(false, X==Y).
oddity(neq_singleton(X, Y)) --> known_test(true, X\==Y).
known_test(Truth, Goal) --> { has_name(Goal) }, !,
    [ 'Test is always ~w: ~W'-[Truth, Goal, [quoted(true),numbervars(true)]] ].
known_test(_, _) --> [].
has_name('$VAR'(_)) :- !.
has_name(Term) :- compound(Term), arg(_, Term, X), nonvar(X), has_name(X), !.

unwinding(Term) --> { var(Term) }, !, [ 'Unknown unwind message: ~p'-[Term] ].
unwinding(abort) --> !, [ 'Execution Aborted' ].
unwinding(halt(_)) --> !, [].
unwinding(thread_exit(Term)) --> !, [ 'Invalid thread_exit/1.  Payload: ~p'-[Term] ].
unwinding(Term) --> [ 'Unknown "unwind" exception: ~p'-[Term] ].

/* An error starts with the place of the text or with the predicate, and what
 * its context adds comes last. */
place(Context) --> { var(Context) }, !.
place(Context) --> supplied(message_location, Context), !.
place(file(File, Line, LinePos, _)) --> !,
    (   { integer(LinePos), LinePos >= 0 } -> { Column is LinePos+1 }, [ url(File:Line:Column) ]
    ;   [ url(File:Line) ]
    ),
    [ ': ' ].
place(stream(Stream, Line, LinePos, _)) --> !,
    { Column is LinePos+1 },
    [ 'Stream ~w:~d:~d '-[Stream, Line, Column] ].
place(autoload(Place)) --> !, [ url(Place), ': ', nl, '  ' ].
place(_) --> [].

caller(_, Context) --> { nonvar(Context), Context = context(PI, _), nonvar(PI) }, !,
    predicate_reference(PI), [ ': ' ].
caller(_, _) --> [].

remark(Context) --> { var(Context) }, !.
remark(Context) --> supplied(message_context, Context), !.
remark(context(_, Text)) --> { nonvar(Text) }, !,
    (   { Text = already_from(Module) } -> [ ' (already imported from ~q)'-[Module] ]
    ;   [ ' (~w)'-[Text] ]
    ).
remark(string(Text, At)) --> !,
    { sub_string(Text, 0, At, After, Before), sub_string(Text, At, After, 0, Rest) },
    [ nl, '~w'-[Before], nl, '** here **', nl, '~w'-[Rest] ].
remark(file_search(Used)) --> !, [ nl, '    Used alias expansions:', nl ], expansions(Used).
remark(_) --> [].

expansions([]) --> [].
expansions([Alias=Expansion|Used]) -->
    [ '        file_search_path(~p, ~p)'-[Alias, Expansion], nl ], expansions(Used).

/* A predicate is named without the module when every module sees it. The name
 * leads to the place of its clauses. */
predicate_reference(Spec) -->
    { spelled(Spec, user, Module, PI, Head),
      (   ( Module == user ; Module == system ) -> Name = PI ; Name = Module:PI   ),
      (   ground(Name) -> Format = '~q' ; Format = '~p'   ),
      Label = ansi(code, Format, [Name]) },
    (   { written_at(Module, Head, Place) } -> [ url(Place, Label) ] ; [ Label ]   ).

/* spelled(+Spec, +Default, -Module, -PI, -Head): what a head or an indicator
 * says about a predicate. */
spelled(Spec, Module, Module, Spec, _) :- var(Spec), !.
spelled(Outer:Spec, _, Module, PI, Head) :- !, spelled(Spec, Outer, Module, PI, Head).
spelled(Name/Arity, Module, Module, Name/Arity, Head) :- !, head_of(Name, Arity, 0, Head).
spelled(Name//Arity, Module, Module, Name//Arity, Head) :- !, head_of(Name, Arity, 2, Head).
spelled(Head, Module, Module, PI, Head) :- callable(Head), !,
    functor(Head, Name, Arity),
    (   atom(Module), predicate_property(Module:Head, non_terminal)
    ->  Count is Arity-2, PI = Name//Count
    ;   PI = Name/Arity
    ).
spelled(Spec, Module, Module, Spec, _).

indicator(Spec, PI) :- nonvar(Spec), ( Spec = _:Inner -> indicator(Inner, PI) ; Spec = _/_, PI = Spec ).

head_of(Name, Count, More, Head) :-
    (   atom(Name), integer(Count), between(0, 1024, Count)
    ->  Arity is Count+More, functor(Head, Name, Arity)
    ;   true
    ).

written_at(Module, Head, File:Line) :-
    atom(Module), nonvar(Head),
    predicate_property(Module:Head, file(File)), predicate_property(Module:Head, line_count(Line)).

place_of(Spec, Before) -->
    { spelled(Spec, user, Module, _, Head), written_at(Module, Head, Place) }, !,
    [ nl, Before, url(Place) ].
place_of(_, _) --> [].

/* '$definition'(+Head): a predicate and where it comes from. */
'$definition'(Head) -->
    { origin(Head, Origin, Text) },
    predicate_reference(Head), [ ansi(predicate(Origin), ' [~w]', [Text]) ].

origin(Head, iso, 'ISO') :- predicate_property(Head, iso), !.
origin(Head, built_in, 'built-in') :- predicate_property(Head, built_in), !.
origin(Head, library(Name), library(Name)) :-
    predicate_property(Head, file(File)), '$library_directory'(Directory),
    atom_concat(Directory, Rest, File), file_name_extension(Name, pl, Rest), !.
origin(Head, module(Module), Module) :- predicate_property(Head, imported_from(Module)), !.
origin(_, user, user).

/* What helps somebody who has called a predicate that does not exist. */
advice((^)/2, _) --> !,
    [ nl, '  ^/2 can only appear as the 2nd argument of setof/3 and bagof/3' ].
advice(Name/Arity, user) --> { only_in_files(Name, Arity, Text) }, !,
    [ nl, '  ', Text, nl,
      '  See FAQ at ', url('https://www.swi-prolog.org/FAQ/ToplevelMode.html') ].
advice(Name/_, Module) -->
    { atom(Name), atom(Module),
      findall(Head, dwim_predicate(Module:Name, Head), Heads), Heads \== [] }, !,
    [ nl, '  However, there are definitions for:', nl ], definitions(Heads).
advice(_, _) --> [].

only_in_files(Name, Arity, Text) :- nonvar(Name), integer(Arity), belongs(Name, Arity, Text).
belongs(?-, 1, '?- is the Prolog prompt').
belongs(:-, 1, 'Directives must be loaded from a file').
belongs(:-, 2, 'Rules must be loaded from a file').
belongs(=>, 2, 'Rules must be loaded from a file').

definitions([]) --> [].
definitions([Head|Heads]) --> [ '        ' ], '$definition'(Head), [ nl ], definitions(Heads).

error_text(Formal) --> supplied(error_message, Formal), !.
error_text(Formal) --> { nonvar(Formal) }, formal(Formal), !.
error_text(Formal) --> [ 'Unknown error term: ~p'-[Formal] ].

formal(instantiation_error) --> [ 'Arguments are not sufficiently instantiated' ].
formal(uninstantiation_error(X)) --> [ 'Uninstantiated argument expected, found ~p'-[X] ].
formal(occurs_check(V, T)) -->
    [ 'Cannot unify ~p with ~p: would create an infinite tree'-[V, T] ].
formal(type_error(evaluable, X)) --> !, [ 'Arithmetic: `~p\' is not a function'-[X] ].
formal(type_error(free_of_attvar, X)) --> !,
    [ 'Type error: `~W\' contains attributed variables'-
      [X, [portray(true), attributes(portray)]] ].
formal(type_error(Type, X)) -->
    [ 'Type error: `~w\' expected, found `~p\''-[Type, X] ],
    { sort_of(X, Article, Sort) },
    [ ' (~w ~w)'-[Article, Sort] ].
formal(domain_error(Domain, X)) -->
    [ 'Domain error: '-[] ],
    (   { nonvar(Domain), Domain = range(Low, High) } -> [ '[~q..~q]'-[Low, High] ]
    ;   [ '`~w\''-[Domain] ]
    ),
    [ ' expected, found `~p\''-[X] ].
formal(existence_error(procedure, Spec)) -->
    { indicator(Spec, PI), spelled(Spec, user, Module, _, _) }, !,
    [ 'Unknown procedure: ' ], predicate_reference(Spec), advice(PI, Module).
formal(existence_error(matching_rule, Goal)) --> !, [ 'No rule matches ~p'-[Goal] ].
formal(existence_error(Kind, X)) --> [ '~w `~p\' does not exist'-[Kind, X] ].
formal(existence_error(Kind, X, Among)) -->
    (   { Kind == export, nonvar(Among), Among = module(Module) }
    ->  [ 'Module ', ansi(code, '~q', [Module]), ' does not export ', ansi(code, '~q', [X]) ]
    ;   [ '~w `~p\' does not exist in ~p'-[Kind, X, Among] ]
    ).
formal(permission_error(Action, Kind, X)) --> { nonvar(Kind) }, refused(Kind, Action, X), !.
formal(permission_error(Action, Kind, X)) -->
    [ 'No permission to ~w ~w `~p\''-[Action, Kind, X] ].
formal(representation_error(What)) -->
    (   { compound(What), What =.. [As, X] }
    ->  [ 'Cannot represent ~W as `~w\''-
          [X, [max_depth(10), max_text(100), portray(true), quoted(true), numbervars(true)], As] ]
    ;   [ 'Cannot represent due to `~w\''-[What] ]
    ).
formal(autoload(no_file(File))) --> [ ansi(code, '~p', [File]), ': No such file' ].
formal(loop_error(File)) -->
    [ 'File search: too many levels of indirections on: ~p'-[File] ].
formal(resource_error(Resource)) --> [ 'Not enough resources: ~w'-[Resource] ].
formal(evaluation_error(What)) --> [ 'Arithmetic: evaluation error: `~p\''-[What] ].
formal(syntax_error(What)) --> [ 'Syntax error: ' ], syntax_error(What).
formal(timeout_error(Action, Stream)) --> [ 'Timeout in ~w from ~p'-[Action, Stream] ].
formal(io_error(Action, Stream)) --> [ 'I/O error in ~w on stream ~p'-[Action, Stream] ].
formal(not_implemented(Kind, X)) -->
    [ '~w `~p\' is not implemented in this version'-[Kind, X] ].
formal(busy(Kind, X)) --> [ '~w `~p\' is busy'-[Kind, X] ].
formal(duplicate_key(Key)) --> [ 'Duplicate key: ~p'-[Key] ].
formal(format(Text)) --> [ 'Format error: ~w'-[Text] ].
formal(format(Format, Args)) --> [ Format-Args ].
formal(determinism_error(Goal, det, Found, goal)) --> { found(Found, ' a choice point', Text) }, !,
    [ 'Goal ~p~w'-[Goal, Text] ].
formal(determinism_error(PI, det, Found, property)) -->
    { declared_det(PI), found(Found, ' a choicepoint', Text) }, !,
    [ 'Deterministic procedure ' ], predicate_reference(PI), [ Text ].
formal(determinism_error(PI, det, Found, Declared)) -->
    { found(Found, ' a choicepoint', Text), declared(Declared, Caller, Guard) },
    [ 'Procedure ' ], predicate_reference(PI), [ Caller, Text, Guard ].
formal(conditional_compilation_error(no_if, Directive)) -->
    [ ':- ~w without :- if'-[Directive] ].
formal(conditional_compilation_error(unterminated, At)) -->
    [ 'Unterminated conditional compilation from '-[], url(At) ].

refused(procedure, assert, X) -->
    { spelled(X, user, Module, _, Head), atom(Module), nonvar(Head),
      predicate_property(Module:Head, ssu) },
    predicate_reference(X),
    [ ': an SSU (Head => Body) predicate cannot have normal Prolog clauses' ].
refused(procedure, Action, X) --> { nonvar(Action), Action = import_into(Module) },
    [ 'No permission to import ' ], predicate_reference(X), [ ' into ~q'-[Module] ].
refused(static_procedure, Action, X) -->
    [ 'No permission to ~w static procedure '-[Action] ], predicate_reference(X), place_of(X, 'Defined at ').
refused(built_in_procedure, Action, X) -->
    [ 'No permission to ~w built-in predicate '-[Action] ], predicate_reference(X),
    [ nl, 'Use :- redefine_system_predicate(+Head) if redefinition is intended' ].
refused(stream, Action, X) -->
    (   { Action == input } -> [ 'No permission to read from output stream `~p\''-[X] ]
    ;   { Action == output } -> [ 'No permission to write to input stream `~p\''-[X] ]
    ).
refused(binary_stream, Action, X) -->
    (   { Action == input } -> [ 'No permission to read characters from binary stream `~p\''-[X] ]
    ;   { Action == output } -> [ 'No permission to write characters to binary stream `~p\''-[X] ]
    ).
refused(text_stream, Action, X) -->
    (   { Action == input } -> [ 'No permission to read bytes from text stream `~p\''-[X] ]
    ;   { Action == output } -> [ 'No permission to write bytes to text stream `~p\''-[X] ]
    ).

found(nondet, With, Text) :- atom_concat(' succeeded with', With, Text).
found(fail, _, ' failed').

declared_det(PI) :-
    strip_module(user:PI, Module, Name/Arity),
    atom(Name), integer(Arity),
    functor(Head, Name, Arity),
    predicate_property(Module:Head, det).

declared(property, ' called from a deterministic procedure', '').
declared(guard, '', ' after $-guard').
declared(guard_in_caller, '', ' after $-guard in caller').

sort_of(X, Article, Sort) :-
    (   sort_of(X, S) -> Sort = S ; Sort = term   ),
    (   sub_atom(Sort, 0, 1, _, First), memberchk(First, [a, e, i, o]) -> Article = an
    ;   Article = a
    ).

sort_of(X, var) :- var(X).
sort_of(X, attributed_variable) :- attvar(X).
sort_of(X, stream) :- blob(X, stream).
sort_of([], empty_list).
sort_of(X, atom) :- atom(X).
sort_of(X, string) :- string(X).
sort_of(X, integer) :- integer(X).
sort_of(X, rational) :- rational(X).
sort_of(X, float) :- float(X).
sort_of(X, dict) :- is_dict(X).
sort_of(X, list) :- is_list(X).
sort_of([_|_], invalid_list).
sort_of(X, compound) :- compound(X).

syntax_error(What) --> { nonvar(What), syntax_text(What, Text) }, !, [ Text ].
syntax_error(undefined_char_escape(X)) --> !,
    [ 'Unknown character escape in quoted atom or string: `\\~w\''-[X] ].
syntax_error(end_of_file_in_quoted(Quote)) --> { quoted_with(Quote, What) }, !,
    [ 'End of file in quoted ~w'-[What] ].
syntax_error(punct(Before, After)) --> !, [ 'Unexpected `~w\' before `~w\''-[Before, After] ].
syntax_error(What) --> { compound(What), What =.. [Expected, Found] }, !,
    [ '~w expected, found '-[Expected], ansi(code, '"~w"', [Found]) ].
syntax_error(What) --> [ '~w'-[What] ].

quoted_with('\'', atom).
quoted_with('"', string).
quoted_with('`', codes).

syntax_text(end_of_clause, 'Unexpected end of clause').
syntax_text(end_of_clause_expected, 'End of clause expected').
syntax_text(end_of_file, 'Unexpected end of file').
syntax_text(end_of_file_in_block_comment, 'End of file in /* ... */ comment').
syntax_text(illegal_number, 'Illegal number').
syntax_text(cannot_start_term, 'Illegal start of term').
syntax_text(quoted_punctuation, 'Operand expected, unquoted comma or bar found').
syntax_text(operator_balance, 'Unbalanced operator').
syntax_text(operator_clash, 'Operator priority clash').
syntax_text(operator_expected, 'Operator expected').
syntax_text(list_rest, 'Unexpected comma or bar in rest of list').
syntax_text(long_string, 'String too long (see style_check/1)').
syntax_text(long_atom, 'Atom too long (see style_check/1)').
