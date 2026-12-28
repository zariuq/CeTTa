/* What a program uses, for its user to see. */
:- module(prolog_statistics, [
    statistics/0, statistics/1, thread_statistics/2, time/1, call_time/2, call_time/3]).
:- meta_predicate time(0), call_time(0, -), call_time(0, -, -).
:- multifile prolog:message//1.
:- autoload(library(error), [existence_error/2, type_error/2]).

/* time(:Goal): each answer of the goal, its failure and its error are told with what it took to get
 * there. */
time(Goal) :-
    measured(Goal, used(Inferences, CPU, Wall), Result),
    ( CPU > 0 -> Lips is truncate(Inferences/CPU) ; Lips = 'Infinite' ),
    print_message(information, time(Inferences, CPU, Wall, Lips)), call(Result).

/* call_time(:Goal, -Time, -Result): Result is true, false or throw(Error). */
call_time(Goal, Time) :- call_time(Goal, Time, Result), call(Result).
call_time(Goal, time{cpu:CPU, inferences:Inferences, wall:Wall}, Result) :-
    measured(Goal, used(Inferences, CPU, Wall), Result).

/* started(Id, State): what had been used when the measurement Id began, or when it was asked for
 * another answer. */
:- dynamic started/2.

measured(Goal, Used, Result) :-
    flag(statistics_measurement, Id, Id+1),
    setup_call_cleanup(true, outcome(Id, Goal, Used, Result), retractall(started(Id, _))).

outcome(Id, Goal, Used, Result) :-
    start(Id), catch(call_cleanup(Goal, Last = yes), Error, true), used(Id, Used),
    (   nonvar(Error) -> !, Result = throw(Error)
    ;   Last == yes -> !, Result = true
    ;   ( Result = true ; start(Id), fail )
    ).
outcome(Id, _, Used, false) :- used(Id, Used).

start(Id) :-
    retractall(started(Id, _)), now(State), assertz(started(Id, State)).
now(state(Inferences, CPU, Wall)) :-
    get_time(Wall), statistics(cputime, CPU), statistics(inferences, Inferences).

/* used(+Id, -Used): without the 16 steps of the measurement itself. */
used(Id, used(Inferences, CPU, Wall)) :-
    statistics(inferences, Inferences1), statistics(cputime, CPU1), get_time(Wall1),
    started(Id, state(Inferences0, CPU0, Wall0)),
    Inferences is max(0, Inferences1-Inferences0-16), CPU is CPU1-CPU0, Wall is Wall1-Wall0.

/* statistics(-Dict): what statistics/0 shows. */
statistics :- statistics(Dict), print_message(information, statistics(Dict)).
statistics(statistics{data:Data, gc:Collections, stacks:Stacks, time:Time}) :-
    statistics(atoms, Atoms), statistics(clauses, Clauses), statistics(modules, Modules),
    statistics(predicates, Predicates),
    Data = counts{atoms:Atoms, clauses:Clauses, modules:Modules, predicates:Predicates},
    statistics(garbage_collection, [Count, Gained, Milliseconds|_]), Seconds is Milliseconds/1000.0,
    Collections = gc{count:Count, gained:Gained, time:Seconds, type:stack, unit:byte},
    stacks(Stacks), times(Time).

stacks(stacks{global:stack{name:global, usage:Global}, local:stack{name:local, usage:Local},
              total:stack{name:stacks, usage:Total}}) :-
    statistics(globalused, Global), statistics(localused, Local), statistics(stack, Total).
times(time{cpu:CPU, epoch:Epoch, inferences:Inferences}) :-
    statistics(cputime, CPU), statistics(process_epoch, Epoch), statistics(inferences, Inferences).

/* A finished thread still has a join report, but its stack has been
 * released. Inspect suspended controls in place, without a signal. */
thread_statistics(Thread, Dict) :-
    thread_property(Thread,status(Status)),
    ( atom(Thread) -> Id=Thread ; integer(Thread) -> Id=Thread ; thread_property(Thread,id(Id)) ),
    ( ( Status==running ; Status==suspended )
    -> catch(live_statistics(Thread,Id,Status,Dict),
             error(permission_error(statistics,thread,_),_),
             (thread_property(Thread,status(Final)),Dict=thread{id:Id,status:Final}))
    ; Dict=thread{id:Id,status:Status} ).

live_statistics(T,Id,Status,thread{id:Id,status:Status,stacks:Stacks,time:Time}) :-
    thread_statistics(T,global,G),thread_statistics(T,globalused,G0),
    thread_statistics(T,local,L),thread_statistics(T,localused,L0),
    thread_statistics(T,trail,B),thread_statistics(T,trailused,B0),
    thread_statistics(T,stack_limit,Limit),
    Reserved is G+L+B,Used is G0+L0+B0,
    Stacks=stacks{global:stack{name:global,allocated:G,usage:G0},
                  local:stack{name:local,allocated:L,usage:L0},
                  trail:stack{name:trail,allocated:B,usage:B0},
                  total:stack{name:stacks,allocated:Reserved,usage:Used,limit:Limit}},
    thread_statistics(T,cputime,CPU),thread_statistics(T,epoch,Epoch),
    thread_statistics(T,inferences,N),Time=time{cpu:CPU,epoch:Epoch,inferences:N}.

prolog:message(time(Inferences, CPU, Wall, Lips)) -->
    { Wall > 0 -> Part is round(100*CPU/Wall) ; Part = 'Infinite' },
    [ '~D inferences, ~3f CPU in ~3f seconds (~w% CPU, ~w Lips)'-[Inferences, CPU, Wall, Part, Lips] ].
prolog:message(statistics(Dict)) -->
    { _{data:Data, gc:Collections, stacks:Stacks, time:Time} :< Dict,
      _{atoms:Atoms, clauses:Clauses, modules:Modules, predicates:Predicates} :< Data,
      _{cpu:CPU, epoch:Epoch, inferences:Inferences} :< Time,
      _{global:Global, local:Local} :< Stacks,
      get_dict(usage, Global, InGlobal), get_dict(usage, Local, InLocal),
      _{count:Count, gained:Gained, time:Seconds} :< Collections,
      format_time(string(Start), '%a %b %d %T %Y', Epoch, posix) },
    [ 'Started at ~s'-[Start], nl,
      '~3f seconds cpu time for ~D inferences'-[CPU, Inferences], nl,
      '~D atoms, ~D predicates, ~D clauses, ~D modules'-[Atoms, Predicates, Clauses, Modules], nl,
      'Stacks: ~D bytes local, ~D bytes global'-[InLocal, InGlobal] ],
    (   { Count > 0 }
    ->  [ nl, '~D garbage collections gained ~D bytes in ~3f seconds.'-[Count, Gained, Seconds] ]
    ;   []
    ).
