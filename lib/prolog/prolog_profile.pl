/* Run a goal and tell where its time went. The engine counts each call at the pair of the
 * caller and the called predicate. These predicates sum up and print. */
:- module(prolog_profile, [profile/1, profile/2, show_profile/1, profile_data/1, profile_procedure_data/2]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(option)).
:- autoload(library(error)).
:- autoload(library(pairs)).
:- meta_predicate profile(0), profile(0, +).

profile(Goal) :- profile(Goal, []).
profile(Goal, Options) :-
    must_be(list, Options),
    option(time(Which), Options, cpu),
    must_be(oneof([cpu, wall]), Which),
    ( Which == cpu -> Clock = cputime ; Clock = walltime ),
    % The clock is always read and every port counted, whatever these would do.
    forall(( member(Name, [exact, sample_rate, ports]), Option =.. [Name, Value], option(Option, Options) ),
           check(Name, Value)),
    profiler(_, false), reset_profiler,
    call_cleanup(( setup_call_cleanup(profiler(_, Clock), once(Goal), profiler(_, false)) -> true ; fail ),
                 show_profile(Options)).

check(exact, Value) :- must_be(oneof([auto, true, false]), Value).
check(sample_rate, Value) :- must_be(between(1.0, 1000), Value).
check(ports, Value) :- must_be(oneof([true, false, classic]), Value).

/* profile_data(-Data): a dict with a summary and a node for each predicate. If the
 * profiler is on, it stops for as long as this takes. */
profile_data(profile{summary:Summary, nodes:Nodes}) :-
    collected(s(Clock, Moves, Overhead, Reclaimed, m(Time, Allocated, Discarded)), Callees, Pairs),
    length(Callees, Known), Count is Known-1, Seconds is Time/1.0e9,
    statistics(garbage_collection, [Collections|_]),
    Summary = summary{samples:Moves, ticks:Time, accounting:Overhead, time:Seconds, nodes:Count,
                      sample_period:0, ports:true, clock:Clock, exact:true, allocated:Allocated,
                      discarded:Discarded, gc_reclaimed:Reclaimed, gc_count:Collections},
    Callees = [_|Seen],
    foldl(node(Callees, Pairs), Seen, Nodes, 2, _).

collected(Summary, Callees, Pairs) :-
    profiler(Old, Old),
    setup_call_cleanup(profiler(_, false), '$profile'(Summary, Callees, Pairs), profiler(_, Old)).

node(Callees, Pairs, p(Predicate, Inclusive), Node, N0, N) :-
    N is N0+1,
    findall(Pair, ( member(Pair, Pairs), arg(2, Pair, N0) ), In),
    findall(Pair, ( member(Pair, Pairs), arg(1, Pair, N0), \+ arg(2, Pair, N0) ), Out),
    exclude(recursive, In, Entries),
    foldl(added, Entries, t(0,0,0,m(0,0,0)), t(Calls, Redos, Exits, Self)),
    Self = m(Time, Allocated, Discarded),
    rest(Inclusive, Self, m(TimeBelow, AllocatedBelow, DiscardedBelow)),
    maplist(relative(1, Callees), In, Callers0), sort(4, @>=, Callers0, Callers),
    maplist(relative(2, Callees), Out, Called0), sort(4, @>=, Called0, Called),
    Node = node{predicate:Predicate, call:Calls, redo:Redos, exit:Exits,
                ticks_self:Time, ticks_siblings:TimeBelow, alloc_self:Allocated, alloc_siblings:AllocatedBelow,
                discarded_self:Discarded, discarded_siblings:DiscardedBelow, callers:Callers, callees:Called}.

recursive(c(N, N, _, _, _, _, _)).
added(c(_, _, C, R, E, m(T,A,D), _), t(C0,R0,E0,m(T0,A0,D0)), t(C1,R1,E1,m(T1,A1,D1))) :-
    C1 is C0+C, R1 is R0+R, E1 is E0+E, T1 is T0+T, A1 is A0+A, D1 is D0+D.
rest(m(T,A,D), m(T0,A0,D0), m(T1,A1,D1)) :- T1 is max(0, T-T0), A1 is max(0, A-A0), D1 is max(0, D-D0).

/* node(Predicate, 0, Time, TimeBelow, Calls, Redos, Exits, Memory) for a caller or a callee */
relative(Which, Callees, Pair, node(Name, 0, Time, TimeBelow, Calls, Redos, Exits, Memory)) :-
    Pair = c(_, _, Calls, Redos, Exits, Self, Inclusive),
    (   recursive(Pair) -> Name = '<recursive>'
    ;   arg(Which, Pair, N), nth1(N, Callees, p(Name, _))
    ),
    Self = m(Time, Allocated, Discarded), rest(Inclusive, Self, m(TimeBelow, AllocatedBelow, DiscardedBelow)),
    Memory = mem(Allocated, AllocatedBelow, Discarded, DiscardedBelow).

profile_procedure_data(Predicate, Node) :-
    profile_data(Data), get_dict(nodes, Data, Nodes),
    member(Node, Nodes), get_dict(predicate, Node, Found),
    (   Found = Predicate -> true ; Found = user:Predicate   ).

show_profile(Options) :-
    must_be(list, Options),
    option(top(Top), Options, 25), must_be(nonneg, Top),
    option(cumulative(Cumulative0), Options, false),
    ( Cumulative0 == true -> Cumulative = true ; Cumulative = false ),
    option(measure(Measure), Options, time), must_be(oneof([time, memory]), Measure),
    profile_data(Data), get_dict(summary, Data, Summary), get_dict(nodes, Data, Nodes),
    map_list_to_pairs(weight(Measure, Cumulative), Nodes, Weighed),
    sort(1, @>=, Weighed, Sorted), pairs_values(Sorted, Ordered),
    total(Measure, Summary, Total),
    line, heading(Measure, Summary), line,
    (   length(Shown, Top), append(Shown, _, Ordered) -> true ; Shown = Ordered   ),
    maplist(row(Measure, Total), Shown), line.

weight(time, false, Node, W) :- get_dict(ticks_self, Node, W).
weight(time, true, Node, W) :- get_dict(ticks_self, Node, A), get_dict(ticks_siblings, Node, B), W is A+B.
weight(memory, false, Node, W) :- get_dict(alloc_self, Node, W).
weight(memory, true, Node, W) :- get_dict(alloc_self, Node, A), get_dict(alloc_siblings, Node, B), W is A+B.
total(time, Summary, T) :- get_dict(ticks, Summary, T).
total(memory, Summary, T) :- get_dict(allocated, Summary, T).

line :- format("~`=t~102|~n").
heading(Measure, Summary) :-
    get_dict(nodes, Summary, Count), get_dict(clock, Summary, Clock),
    (   Measure == time -> get_dict(time, Summary, T), format(atom(All), "Total time: ~3f seconds", [T])
    ;   get_dict(allocated, Summary, A), format(atom(All), "Allocated: ~D bytes", [A])
    ),
    format("Number of predicates: ~D~t~31|[exact ~w time, all ports]~t~w~102|~n", [Count, Clock, All]),
    (   Measure == time -> Words = "Time:Self + Time:Children" ; Words = "Bytes:Self + Bytes:Children"   ),
    format("Predicate~t~w~47|~t~w~64|~t~w~102|~n", ["Calls + Redos", "Exits + Fails", Words]).

row(Measure, Total, Node) :-
    get_dict(predicate, Node, Predicate), get_dict(call, Node, Calls),
    get_dict(redo, Node, Redos), get_dict(exit, Node, Exits), Fails is Calls+Redos-Exits,
    (   ( Predicate = user:Name ; Predicate = system:Name ) -> true ; Name = Predicate   ),
    format("~q~t ~D~39| + ~D~t~8+~t~D~9+ + ~D~t~8+", [Name, Calls, Redos, Exits, Fails]),
    (   Measure == time -> get_dict(ticks_self, Node, A), get_dict(ticks_siblings, Node, B),
        share(A, Total, PA), share(B, Total, PB), SA is A/1.0e9, SB is B/1.0e9,
        format("~t~2fs.(~w%) + ~2fs.(~w%)~102|~n", [SA, PA, SB, PB])
    ;   get_dict(alloc_self, Node, A), get_dict(alloc_siblings, Node, B),
        format("~t~D + ~D~102|~n", [A, B])
    ).
share(A, Total, Text) :-
    (   Total =:= 0 -> Percent = 0.0 ; Percent is 100.0*A/Total   ),
    format(atom(Text), "~t~1f~5|", [Percent]).
