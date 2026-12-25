/* Debug messages by topic, and assertions. */
:- module(prolog_debug, [debug/1, nodebug/1, debug/3, debugging/1, debugging/2,
                         list_debug_topics/0, list_debug_topics/1, debug_message_context/1,
                         assertion/1]).
:- autoload(library(lists)).
:- autoload(library(error)).
:- autoload(library(option)).
:- meta_predicate debug(+, +, :), assertion(0).
:- multifile prolog:debug_print_hook/3, prolog:assertion_failed/2, prolog:message//1.
:- dynamic topic/3.  % topic(Topic, On, Outputs)

debugging(Topic) :-
    (   ground(Topic) -> topic(Topic, true, _), !
    ;   topic(Topic, true, _)
    ).

debugging(Topic, On) :-
    note_topics,
    topic(Topic, On, _).

/* Topic > Output, or the topic alone, whose messages go to user_error. */
debug(Spec) :-
    topic_output(Spec, Topic, Output),
    switched(Topic, Old),
    (   Old == [], \+ prolog_load_context(source, _), \+ called(Topic)
    ->  print_message(warning, debug_no_topic(Topic))
    ;   true
    ),
    (   Old == [] -> added(Output, [], Outputs), assertz(topic(Topic, true, Outputs))
    ;   forall(member(topic(T, _, Before), Old),
               ( added(Output, Before, Outputs), assertz(topic(T, true, Outputs)) ))
    ).

nodebug(Spec) :-
    topic_output(Spec, Topic, Output),
    switched(Topic, Old),
    (   Old == [], \+ prolog_load_context(source, _), \+ called(Topic)
    ->  print_message(warning, debug_no_topic(Topic))
    ;   true
    ),
    (   Old == [] -> assertz(topic(Topic, false, []))
    ;   forall(member(topic(T, _, Before), Old),
               ( removed(Output, Before, Outputs),
                 ( Outputs == [] -> On = false ; On = true ),
                 assertz(topic(T, On, Outputs)) ))
    ).

topic_output(Spec, Topic, Output) :-
    (   nonvar(Spec), Spec = (Topic > To) -> Output = to(To)
    ;   Topic = Spec, Output = any
    ).

switched(Topic, Old) :-
    (   var(Topic) -> note_topics ; true   ),
    findall(topic(Topic, On, Outputs), retract(topic(Topic, On, Outputs)), Old).

added(any, [], [user_error]) :- !.
added(any, Outputs, Outputs).
added(to(X), Outputs, All) :-
    (   member(Y, Outputs), Y == X -> All = Outputs ; append(Outputs, [X], All)   ).

removed(any, _, []).
removed(to(X), Outputs, Rest) :- exclude(==(X), Outputs, Rest).

/* The program knows the topics for which it has messages or tests. */
note_topics :-
    forall(called(Topic),
           ( topic(Known, _, _), Known =@= Topic -> true ; assertz(topic(Topic, false, [])) )).

called(Topic) :-
    predicate_property(M:Head, number_of_rules(Rules)), Rules > 0,
    \+ predicate_property(M:Head, imported_from(_)),
    module_property(M, class(Class)), \+ memberchk(Class, [system, library]),
    clause(M:Head, Body),
    names_topic(Body, M, Topic).

/* A topic that is known only when the goal runs is none of them. */
names_topic(Goal, _, _) :- var(Goal), !, fail.
names_topic(debug(Topic, _, _), _, Found) :- !, nonvar(Topic), Topic = Found.
names_topic(debugging(Topic), _, Found) :- !, nonvar(Topic), Topic = Found.
names_topic(M:Goal, _, Topic) :- !, atom(M), names_topic(Goal, M, Topic).
names_topic(Goal, M, Topic) :-
    callable(Goal),
    predicate_property(M:Goal, meta_predicate(Spec)),
    arg(I, Spec, Meta), ( Meta == 0 ; Meta == ^ ),
    arg(I, Goal, Part),
    names_topic(Part, M, Topic).

debug(Topic, Format, Args) :-
    (   topic(Topic, true, Outputs)
    ->  (   prolog:debug_print_hook(Topic, Format, Args) -> true
        ;   print_debug(Outputs, Topic, Format, Args)
        )
    ;   true
    ).

print_debug([], _, _, _).
print_debug([Output|Outputs], Topic, Format, Args) :-
    (   is_stream(Output) -> print_debug_line(Output, Topic, Format, Args)
    ;   setup_call_cleanup(open(Output, append, Stream),
                           print_debug_line(Stream, Topic, Format, Args),
                           close(Stream))
    ),
    print_debug(Outputs, Topic, Format, Args).

print_debug_line(Stream, Topic, Format, Args) :-
    print_message_lines(Stream, kind(debug(Topic)), [Format-Args]).

/* debug_message_context(+What) and (-What) change the flag message_context. */
debug_message_context(Change) :-
    nonvar(Change), Change = +What, !,
    current_prolog_flag(message_context, Old),
    (   member(X, Old), X == What -> true
    ;   append(Old, [What], New), set_prolog_flag(message_context, New)
    ).
debug_message_context(Change) :-
    nonvar(Change), Change = -What,
    current_prolog_flag(message_context, Old),
    exclude(==(What), Old, New),
    set_prolog_flag(message_context, New).

list_debug_topics :- list_debug_topics([]).

list_debug_topics(Options) :-
    (   ( atom(Options), Options \== [] ; string(Options) ) -> Wanted = [search(Options)]
    ;   must_be(list, Options), Wanted = Options
    ),
    note_topics,
    findall(debug_topic(Topic, Text, On, Outputs),
            ( topic(Topic, On, Outputs), format(string(Text), '~q', [Topic]),
              listed(Wanted, Text, On, Outputs) ),
            Topics),
    print_message(information, debug_topics(Topics)).

listed(Wanted, Text, On, Outputs) :-
    (   option(active(Active), Wanted) -> On == Active ; true   ),
    (   option(output(Output), Wanted) -> memberchk(Output, Outputs) ; true   ),
    (   option(search(Part), Wanted)
    ->  string_lower(Text, Lower), string_lower(Part, Sought),
        once(sub_string(Lower, _, _, _, Sought))
    ;   true
    ).

prolog:message(debug_no_topic(Topic)) --> [ '~q: no matching debug topic (yet)'-[Topic] ].
prolog:message(debug_topics(Topics)) -->
    [ ansi(bold, '~w~t ~w~35| ~w~n', ['Debug Topic', 'Activated', 'To']), '~`―t~48|', nl ],
    topic_lines(Topics).

topic_lines([]) --> [].
topic_lines([debug_topic(_, Text, On, Outputs)|Topics]) -->
    (   { On == false } -> [ '~s~t -~35|'-[Text] ]
    ;   { Outputs == [user_error] } -> [ ansi(bold, '~s~t \u2714~35|', [Text]) ]
    ;   [ ansi(bold, '~s~t \u2714~35| ~q', [Text, Outputs]) ]
    ),
    ( { Topics == [] } -> [] ; [ nl ] ),
    topic_lines(Topics).

/* The bindings of the goal do not count. An unwind passes through. */
assertion(Goal) :-
    \+ \+ holds(Goal), !.
assertion(Goal) :-
    failed_assertion(fail, Goal).

holds(Goal) :-
    catch(Goal, Ball, true),
    (   var(Ball) -> true
    ;   Ball = unwind(_) -> throw(Ball)
    ;   failed_assertion(Ball, Goal)
    ).

failed_assertion(Reason, Goal) :-
    (   prolog:assertion_failed(Reason, Goal) -> true
    ;   print_message(error, assertion_failed(Goal)),
        throw(error(assertion_error(Reason, Goal), _))
    ).
