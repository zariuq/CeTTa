/* Messages are terms. A term is translated into a list of line elements. The
 * hooks of the program can take these over. Otherwise they are printed, every
 * line behind the prefix of the kind of the message. */
:- module('$messages', [print_message/2, print_message_lines/3, message_to_string/2,
                        translate_message//1, (version)/0, (version)/1]).
:- autoload(library(error)).
:- multifile prolog:message//1, prolog:error_message//1, prolog:message_context//1,
             prolog:message_location//1, prolog:message_action/2,
             prolog:message_prefix_hook/2, prolog:message_line_element/2.
:- dynamic version_message/1.
:- public predicate_reference//1.

print_message(Kind, Term) :-
    (   var(Kind) -> instantiation_error(Kind)
    ;   ( atom(Kind) ; Kind = debug(_) ) -> true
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
    (   var(Stream) -> instantiation_error(Stream) ; true   ),
    (   is_list(Lines) -> true
    ;   var(Lines) -> instantiation_error(Lines)
    ;   type_error(list, Lines)
    ),
    prefixes(Prefix, Lines, First, Next, Kind),
    with_colors(Stream),
    elements(Lines, First, Next, Context, Elements, Rest),
    (   nonvar(Kind)
    ->  All = [begin(Kind, Context)|Elements], Rest = [end(Context)]
    ;   All = Elements, Rest = []
    ),
    put_elements(All, Stream).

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

/* The flag tells what else belongs to the prefix. There is one thread, and
 * its name says nothing. */
message_context(Context) :-
    (   current_prolog_flag(message_context, List), is_list(List) -> true ; List = []   ),
    findall(Part, ( member(X, List), context_part(X, Part) ), Parts),
    atomic_list_concat(Parts, Context).

context_part(X, Part) :-
    (   prolog:message_prefix_hook(X, Text) -> true
    ;   X == time -> now('%T.%3f', Text)
    ;   nonvar(X), X = time(Format), now(Format, Text)
    ),
    atomic_concat(Text, ' ', Part).

now(Format, Text) :-
    get_time(Stamp),
    format_time(string(Text), Format, Stamp).

atomic_concat(X, Y, Z) :- atomic_list_concat([X, Y], Z).

/* Translation. The program's own text comes first. */
translate_message(Term) --> { var(Term) }, !, unknown(Term).
translate_message(Term) --> prolog:message(Term), !.
translate_message(Term) --> message(Term), !.
translate_message(Term) --> unknown(Term).

unknown(Term) --> [ 'Unknown message: ~p'-[Term] ].

message(error(Formal, Context)) -->
    { nonvar(Formal) }, !,
    place(Context), caller(Formal, Context), error_text(Formal), remark(Context).
message(format(Format, Args)) --> [ Format-Args ].
message(goal_failed(What, Goal)) --> [ 'Goal (~w) failed: ~p'-[What, Goal] ].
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
message(unwind(Term)) --> { nonvar(Term) }, unwinding(Term).
message(singletons(_, Names)) --> [ 'Singleton variables: ~w'-[Names] ].
message(compiler_warnings(_, _)) --> [].
message(discontiguous(PI, Current)) -->
    [ 'Clauses of ' ], predicate_reference(PI), [ ' are not together in the source-file', nl ],
    [ 'Current predicate: ' ], predicate_reference(Current), [ nl ],
    [ 'Use ', ansi(code, ':- discontiguous ~p.', [PI]), ' to suppress this message' ].
message(redefined_procedure(Kind, PI)) -->
    [ 'Redefined ~w procedure '-[Kind] ], predicate_reference(PI).
message(import_private(Into, PI)) -->
    [ 'import/1: ' ], predicate_reference(PI),
    [ ' is not exported (still imported into ~q)'-[Into] ].
message(ignored_weak_import(Into, From:PI)) -->
    [ 'Local definition of ', ansi(code, '~q', [Into:PI]),
      ' overrides weak import from ~q'-[From] ].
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
message(halt) --> [ halt ].
message(assertion_failed(Goal)) --> [ 'Assertion failed: ~p'-[Goal] ].

unwinding(abort) --> [ 'Execution Aborted' ].
unwinding(halt(_)) --> [].
unwinding(thread_exit(Term)) --> [ 'Invalid thread_exit/1.  Payload: ~p'-[Term] ].

/* An error starts with the place of the text or with the predicate, and what
 * its context adds comes last. */
place(Context) --> { var(Context) }, !.
place(Context) --> prolog:message_location(Context), !.
place(file(File, Line, LinePos, _)) --> !,
    (   { LinePos >= 0 } -> { Column is LinePos+1 }, [ url(File:Line:Column) ]
    ;   [ url(File:Line) ]
    ),
    [ ': ' ].
place(stream(Stream, Line, LinePos, _)) --> !,
    { Column is LinePos+1 },
    [ 'Stream ~w:~d:~d '-[Stream, Line, Column] ].
place(_) --> [].

caller(_, Context) --> { nonvar(Context), Context = context(PI, _), nonvar(PI) }, !,
    predicate_reference(PI), [ ': ' ].
caller(_, _) --> [].

remark(Context) --> { var(Context) }, !.
remark(Context) --> prolog:message_context(Context), !.
remark(context(_, Text)) --> { nonvar(Text) }, !, [ ' (~w)'-[Text] ].
remark(string(Text, At)) --> !,
    { sub_string(Text, 0, At, After, Before), sub_string(Text, At, After, 0, Rest) },
    [ nl, '~w'-[Before], nl, '** here **', nl, '~w'-[Rest] ].
remark(_) --> [].

/* A predicate is named without the module when every module sees it. */
predicate_reference(Spec) -->
    { plain_indicator(Spec, PI), ( ground(PI) -> Format = '~q' ; Format = '~p' ) },
    [ ansi(code, Format, [PI]) ].

plain_indicator(Spec, Spec) :- var(Spec), !.
plain_indicator(Module:Spec, PI) :- !,
    plain_indicator(Spec, Plain),
    (   ( Module == user ; Module == system ) -> PI = Plain ; PI = Module:Plain   ).
plain_indicator(Name/Arity, Name/Arity) :- !.
plain_indicator(Name//Arity, Name//Arity) :- !.
plain_indicator(Head, Name/Arity) :- callable(Head), !, functor(Head, Name, Arity).
plain_indicator(Spec, Spec).

error_text(Formal) --> prolog:error_message(Formal), !.
error_text(Formal) --> { nonvar(Formal) }, formal(Formal), !.
error_text(Formal) --> [ 'Unknown error term: ~p'-[Formal] ].

formal(instantiation_error) --> [ 'Arguments are not sufficiently instantiated' ].
formal(uninstantiation_error(X)) --> [ 'Uninstantiated argument expected, found ~p'-[X] ].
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
formal(existence_error(procedure, PI)) --> !,
    [ 'Unknown procedure: ' ], predicate_reference(PI),
    (   { nonvar(PI), PI = _:Plain, Plain == (^)/2 ; PI == (^)/2 }
    ->  [ nl, '  ^/2 can only appear as the 2nd argument of setof/3 and bagof/3' ]
    ;   []
    ).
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

refused(static_procedure, Action, X) -->
    [ 'No permission to ~w static procedure '-[Action] ], predicate_reference(X).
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
syntax_error(What) --> { compound(What), What =.. [Expected, Found] }, !,
    [ '~w expected, found '-[Expected], ansi(code, '"~w"', [Found]) ].
syntax_error(What) --> [ '~w'-[What] ].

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
