/* Print the calls of some predicates while the program goes on.
 *
 *     ?- trace(area/2).                   call, exit, redo and fail
 *     ?- trace(area/2, [call,-redo]).     change what is printed
 *     ?- trace(area(_,A), exit(A > 10)).  only if the condition holds
 */
:- module(prolog_trace, [trace/1, trace/2, tracing/2, list_tracing/0, notraceall/0]).
:- autoload(library(error), [must_be/2, domain_error/2, existence_error/2, instantiation_error/1, type_error/2]).
:- autoload(library(lists), [member/2, memberchk/2, append/3, select/3]).
:- autoload(library(prolog_wrap), [wrap_predicate/4, unwrap_predicate/2]).
:- meta_predicate trace(:), trace(:, +), tracing(:, -).
:- multifile prolog:message//1.

/* traced(Head, Ports): Head is Module:General, and Ports has the terms Port(Condition) in the order
 * of ports/1. A condition is a goal with the variables of Head. The newest one comes first. */
:- dynamic traced/2.
ports([call, exit, redo, fail]).

/* apart(:Goal): what Goal calls is no part of the program, so nothing is printed of it. */
:- thread_local apart/0.
apart(Goal) :- setup_call_cleanup(asserta(apart, Mark), once(Goal), erase(Mark)).

trace(Spec) :- trace(Spec, all).
trace(Spec, Change) :- strip_module(Spec, Module, Plain), apart(trace(Module, Plain, Change)).
trace(Module, Plain, Change) :-
    ( var(Plain) -> instantiation_error(Plain) ; true ),
    changes(Change, Module, Changes),
    (   Plain = Name/Arity -> true
    ;   Plain = Name//Count -> must_be(nonneg, Count), Arity is Count+2
    ;   atom(Plain) -> Name = Plain
    ;   callable(Plain) -> true
    ;   type_error(predicate_indicator, Plain)
    ),
    (   var(Name)
    ->  functor(Plain, F, N), functor(General, F, N),
        ( Plain =@= General -> true ; domain_error(most_general_term, Plain) ),
        prolog_debug_tools:predicates(Module:F/N, [Home:General]), Plain = General,
        change(Changes, Home:General)
    ;   must_be(atom, Name), ( var(Arity) -> Which = Name ; Which = Name/Arity ),
        prolog_debug_tools:predicates(Module:Which, Heads),
        forall(member(Head, Heads), change(Changes, Head))
    ).

/* changes(+Spec, +Module, -Changes): +(Port, Condition) or -(Port) for each port. */
changes(Spec, _, _) :- var(Spec), !, instantiation_error(Spec).
changes([], _, []) :- !.
changes([Spec|Specs], Module, Changes) :- !,
    changes(Spec, Module, First), changes(Specs, Module, Rest), append(First, Rest, Changes).
changes(-Spec, Module, Changes) :- !,
    changes(Spec, Module, Changes0), findall(-(Port), member(+(Port,_), Changes0), Changes).
changes(+Spec, Module, Changes) :- !, changes(Spec, Module, Changes).
changes(all, _, Changes) :- !, ports(Ports), findall(+(Port,true), member(Port, Ports), Changes).
changes(Port, _, [+(Port,true)]) :- atom(Port), ports(Ports), memberchk(Port, Ports), !.
changes(Spec, Module, [+(Port,Condition)]) :-
    compound(Spec), Spec =.. [Port,Goal], ports(Ports), memberchk(Port, Ports), !,
    ( Goal == true -> Condition = true ; Condition = Module:Goal ).
changes(Spec, _, _) :- domain_error(trace_port, Spec).

/* The clauses of a predicate go on as they were. Its calls go through run/3 as long as something is
 * printed of them. */
change(Changes, Head) :-
    ( traced(Head, Ports0) -> true ; Ports0 = [] ),
    changed(Changes, Ports0, Ports1), ports(Order),
    findall(Head-Shown, ( member(Port, Order), Shown =.. [Port,_], member(Shown, Ports1) ), Found),
    same_head(Found, Head, Ports),
    retractall(traced(Head, _)),
    (   Ports == [] -> ( Ports0 == [] -> true ; unwrap_predicate(Head, trace) )
    ;   asserta(traced(Head, Ports)),
        ( Ports0 == [] -> wrap_predicate(Head, trace, Goal, prolog_trace:run(Head, Goal)) ; true )
    ),
    names(Ports, Names), print_message(informational, trace(Head, Names)).
changed([], Ports, Ports).
changed([Change|Changes], Ports0, Ports) :-
    ( Change = -(Port) ; Change = +(Port,_) ), !,
    Old =.. [Port,_], ( select(Old, Ports0, Ports1) -> true ; Ports1 = Ports0 ),
    ( Change = +(_,Condition) -> New =.. [Port,Condition], Ports2 = [New|Ports1] ; Ports2 = Ports1 ),
    changed(Changes, Ports2, Ports).
same_head([], _, []).
same_head([Head-Port|Found], Head, [Port|Ports]) :- same_head(Found, Head, Ports).
names(Ports, Names) :-
    findall(Port, ( member(Shown, Ports), functor(Shown, Port, _) ), All),
    ( ports(All) -> Names = [all] ; Names = All ).

/* tracing(:Head, -Ports): Ports is [all], or has the names of the ports, each with its condition if it
 * has one. */
tracing(Spec, Ports) :-
    strip_module(Spec, Module, Head),
    (   var(Head) -> Home = _
    ;   callable(Head), ( predicate_property(Module:Head, imported_from(Home)) -> true
                        ; predicate_property(Module:Head, built_in) -> Home = system ; Home = Module )
    ),
    traced(Home:Head, Shown), brief(Shown, Home, Ports).
brief(Shown, Home, Ports) :-
    (   member(Port, Shown), arg(1, Port, Condition), Condition \== true -> in_words(Shown, Home, Ports)
    ;   names(Shown, Ports)
    ).
in_words([], _, []).
in_words([Shown|More], Home, [Port|Ports]) :-
    Shown =.. [Name,Condition],
    (   Condition == true -> Port = Name
    ;   Condition = Module:Goal, Module == Home -> Port =.. [Name,Goal]
    ;   Port = Shown
    ),
    in_words(More, Home, Ports).

list_tracing :-
    findall(trace(Home:Head, Ports), ( traced(Home:Head, Shown), brief(Shown, Home, Ports) ), Points),
    print_message(informational, tracing(Points)).
notraceall :- forall(clause(traced(Head, _), true), trace(Head, -all)).

/* run(+Head, :Goal): the call Head, which is done by Goal. */
run(Head, Goal) :-
    prolog_current_frame(Frame), prolog_frame_attribute(Frame, level, Level), get_time(Start),
    Call = #{frame:Frame, level:Level, start:Start},
    passes(call, Head, Call),
    (   call_cleanup(Goal, Last = true),
        (   Last == true -> !, passes(exit, Head, Call)
        ;   passes(exit, Head, Call) ; passes(redo, Head, Call), fail
        )
    ;   passes(fail, Head, Call), fail
    ).
passes(Port, Head, Call) :- ( apart -> true ; apart(shows(Port, Head, Call)) ).
shows(Port, Head, Call) :-
    (   Shown =.. [Port,Condition],
        \+ \+ ( traced(Head, Ports), memberchk(Shown, Ports), call(Condition) )
    ->  print_message(debug, frame(Head, trace(Port, Call)))
    ;   true
    ).

prolog:message(trace(Head, Ports)) --> [ '    ' ], '$definition'(Head), shown(Ports).
prolog:message(tracing(Points)) -->
    (   { Points == [] } -> [ 'No traced predicates (see trace/1,2)' ]
    ;   [ 'Trace points (see trace/1,2) on:' ], points(Points)
    ).
prolog:message(frame(Head, trace(Port, Call))) -->
    { get_time(Now), Spent is 1000*(Now-Call.start), port_label(Port, Label),
      ( Head = Module:Goal, ( Module == user ; Module == system ) -> true ; Goal = Head ),
      current_prolog_flag(debugger_write_options, Options) },
    ( { Port == call } -> [ ' T [~D] '-[Call.level] ] ; [ ' T [~D +~1fms] '-[Call.level, Spent] ] ),
    [ '~w: ~W'-[Label, Goal, Options] ].
port_label(call, 'Call').
port_label(exit, 'Exit').
port_label(redo, 'Redo').
port_label(fail, 'Fail').

shown([]) --> !, [ ' Not tracing' ].
shown(Ports) --> [ ': ~w'-[Ports] ].
points([]) --> [].
points([trace(Head, Ports)|Points]) -->
    (   { member(Port, Ports), compound(Port) }
    ->  { copy_term(Head-Ports, Head1-Ports1, _), numbervars(Head1-Ports1, 0, _) },
        [ nl, '    ~p: ~p'-[Head1, Ports1] ]
    ;   [ nl, '    ' ], '$definition'(Head), shown(Ports)
    ),
    points(Points).
