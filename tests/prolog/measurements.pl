:- use_module(laws).
:- use_module(library(statistics)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* What goals use. The numbers differ from run to run, but not what is told and when. */
:- dynamic told/1.
:- multifile user:message_hook/3.
user:message_hook(time(Inferences, CPU, Wall, _), information, [Format-Arguments]) :-
    ( integer(Inferences), number(CPU), CPU >= 0, number(Wall), Wall >= 0 -> R = numbers ; R = no ),
    length(Arguments, N), assertz(told(time(R, Format, N))).
user:message_hook(statistics(_), information, [Format-_|_]) :- assertz(told(statistics(Format))).
tell(X) :- assertz(told(X)).
story(Goal, Story) :-
    retractall(told(_)), catch(( Goal, fail ; true ), E, true), ( nonvar(E) -> tell(E) ; true ),
    findall(T, told(T), Story0), short(Story0, Story).
short([], []).
short([X|Xs], [Y|Ys]) :- ( X = time(numbers, _, 5) -> Y = time ; Y = X ), short(Xs, Ys).

/* time(:Goal) tells the time to each answer, and the time to the failure or the error at the end. */
% A growth counts whenever it happens, also after a collection.
law(forall(between(1,8,_), (garbage_collect,grows)), x, [x]).
law(( retractall(told(_)), time(true), findall(T, told(T), L) ), L,
    [[time(numbers, '~D inferences, ~3f CPU in ~3f seconds (~w% CPU, ~w Lips)', 5)]]).
law(( member(G, [true, fail, throw(oops), member(_, [1, 2]), ( member(X, [1, 2, 3]), X < 3 ),
     ( member(X, [1, 2]), ( X < 2 ; throw(oops) ) )]), story(( time(G), tell(answer) ), S) ), S,
    [[time, answer], [time], [time, oops], [time, answer, time, answer],
     [time, answer, time, answer, time], [time, answer, time, oops]]).
law(( story(( time(time(member(X, [1, 2]))), tell(X) ), S) ), S, [[time, time, 1, time, time, 2]]).
law(( story(( time(member(X, [1, 2])), time(member(Y, [1, 2])), tell(X-Y) ), S) ), S,
    [[time, time, 1-1, time, 1-2, time, time, 2-1, time, 2-2]]).
law(( story(( once(time(member(X, [1, 2]))), tell(X) ), S) ), S, [[time, 1]]).
law(( member(G, [_, 1]), catch(time(G), error(E, _), true) ), E,
    [instantiation_error, type_error(callable, 1)]).
law(( member(G, [time(true), call_time(true, _), call_time(fail, _, _), call_time(throw(x), _, _),
     time(member(_, [1]))]), call_cleanup(G, D = yes), D == yes ), x, [x, x, x, x, x]).

/* call_time(:Goal, -Dict, -Result) */
keys(Dict, Tag-Keys) :- dict_pairs(Dict, Tag, Pairs), kinds(Pairs, Keys).
kinds([], []).
kinds([K-V|Pairs], [K-T|Kinds]) :-
    ( integer(V) -> T = integer ; number(V) -> T = number ; T = other ), kinds(Pairs, Kinds).
law(( call_time(true, D), keys(D, Ks) ), Ks, [time-[cpu-number, inferences-integer, wall-number]]).
law(( member(G, [true, fail, throw(oops), member(_, [1, 2])]), call_time(G, D, R),
     is_dict(D, time) ), R, [true, false, throw(oops), true, true]).
law(( member(G, [true, fail, throw(oops), member(_, [1, 2])]),
     catch(findall(x, call_time(G, _), L), E, L = E) ), L, [[x], [], oops, [x, x]]).
law(( numlist(1, 20000, L), call_time(last(L, _), D1), get_dict(inferences, D1, N),
     ( N > 10000, N < 100000 -> R = right ; R = N ) ), R, [right]).

/* All that the program has used. */
law(( member(Key, [global_stack,local_stack,trail]),
      statistics(Key,[Used,Free]), integer(Used), integer(Free), Used>=0, Free>=0 ),
    Key,[global_stack,local_stack,trail]).
law(( statistics(stacks,[G,L]), G>0, L>0, statistics(trail,T), statistics(trailused,U),
      T>=0, U>=0 ), x,[x]).

% After a full collection a discarded value no longer takes global
% space. The same value needed by a later goal remains in the graph.
space(T,G) :- garbage_collect, statistics(trailused,T), statistics(globalused,G).
delta(T,G,X,Y) :- space(A,B), X is A-T, Y is B-G.
discard(V,N,X,Y) :- space(T,G), length(V,N), delta(T,G,X,Y), !.
discard(_,_,_,_) :- fail.
retain(V,N,X,Y) :- space(T,G), length(V,N), delta(T,G,X,Y), length(V,N), !.
retain(_,_,_,_) :- fail.
compare_space :-
    discard(_,1,T,G), discard(_,10000,T1,G1),
    retain(_,1,U,H), retain(_,10000,U1,H1),
    T1=<T, G1=<G, U1>=U, H1>H, H1>G1.
law(compare_space, x, [x]).
law(( statistics(local_shifts,X), deep_choices(256), statistics(local_shifts,Y),
      garbage_collect,statistics(local_shifts,Z), X=<Y, Y=<Z ), x,[x]).
grows :-
    statistics(global_shifts,A), between(4,22,I), \+ \+ (N is 1<<I, nested(N,_)),
    statistics(global_shifts,B), B > A, !.
nested(0,a) :- !.
nested(N,s(T)) :- N1 is N-1, nested(N1,T).
deep_choices(0) :- !.
deep_choices(N) :- M is N-1, deep_choices(M), !.
deep_choices(_) :- fail.

law(( statistics(D), get_dict(data, D, C), get_dict(time, D, T), get_dict(stacks, D, S), findall(K,
     ( member(K, [atoms, modules, predicates]), get_dict(K, C, V), integer(V), V > 0 ), Ks),
     keys(T, Ts), get_dict(total, S, _), is_dict(D, Tag) ), [Tag, Ks, Ts],
    [[statistics, [atoms, modules, predicates], time-[cpu-number, epoch-number, inferences-integer]]]).
law(( retractall(told(_)), statistics, findall(T, told(T), L) ), L, [[statistics('Started at ~s')]]).
law(( thread_statistics(main, D), get_dict(id, D, Id), get_dict(status, D, S), get_dict(time, D, T),
     keys(T, Ts), ( thread_statistics(no_such_thread, _) -> R = yes ; R = no ) ), [Id, S, Ts, R],
    raises(existence_error(thread, no_such_thread))).

/* ----- All keys ----- */

shape(V, integer) :- integer(V), V >= 0, !.
shape(V, float) :- float(V), V >= 0, !.
shape(V, list(N)) :- is_list(V), forall(member(X, V), ( integer(X), X >= -1 )), length(V, N).
law(( member(K, [agc, agc_gained, atoms, atom_space, c_stack, cgc, cgc_gained, clauses, codes, engines, engines_created,
                 errors, functors, functor_space, global, globalused, global_shifts, heapused, indexes_created,
                 indexes_destroyed, inferences, local, local_shifts, localused, modules, predicates, self_inferences,
                 shared_table_space_used, stack, stack_limit, table_space_used, threads, threads_created, threads_peak,
                 trail, trail_shifts, trailused, warnings]),
      \+ ( statistics(K, V), shape(V, integer) ) ), K, []).
law(( member(K, [agc_time, cgc_time, cputime, epoch, process_cputime, process_epoch, self_cputime, shift_time,
                 thread_cputime]), \+ ( statistics(K, V), shape(V, float) ) ), K, []).
law(( member(K, [atom_garbage_collection, clause_garbage_collection, core, garbage_collection, global_stack,
                 local_stack, memory, program, real_time, runtime, stack_shifts, stacks, system_time, walltime]),
      statistics(K, V), shape(V, T) ), K-T,
    [atom_garbage_collection-list(3), clause_garbage_collection-list(3), core-list(2), garbage_collection-list(4),
     global_stack-list(2), local_stack-list(2), memory-list(2), program-list(2), real_time-list(2), runtime-list(2),
     stack_shifts-list(3), stacks-list(2), system_time-list(2), walltime-list(2)]).

/* What a thread did counts for the one that joins it, not for its own share. */
busy(0) :- !.
busy(N) :- M is N-1, busy(M).
both(All, Own) :- statistics(inferences, All), statistics(self_inferences, Own).
law(( both(All0, Own0), thread_create(busy(100000), T, []), thread_join(T), both(All, Own),
      ( All-All0 >= 100000 -> A = counted ; A = missing ), ( Own-Own0 < 50000 -> B = own ; B = foreign ) ), A-B, [counted-own]).
law(( statistics(threads_created, A), thread_create(true, T, []), thread_join(T), statistics(threads_created, B),
      statistics(threads_peak, P), N is B-A, ( P >= 2 -> true ; N = P ) ), N, [1]).
law(( statistics(engines_created, A), engine_create(x, true, E), engine_destroy(E), statistics(engines_created, B), N is B-A ),
    N, [1]).
law(( statistics(thread_cputime, A), thread_create(busy(200000), T, []), thread_join(T), statistics(thread_cputime, B), B > A ),
    x, [x]).

/* A sweep takes the names away that nobody holds. */
make_names(N) :- forall(between(1, N, I), atom_concat(statistics_name_, I, _)).
law(( make_names(5000), statistics(atoms, A), garbage_collect_atoms, statistics(atoms, B), statistics(agc, N), N > 0, B =< A ),
    x, [x]).
:- dynamic row/1.
law(( statistics(cgc_gained, A), forall(between(1, 5000, I), assertz(row(I))), retractall(row(_)), garbage_collect_clauses,
      statistics(cgc_gained, B), statistics(cgc, N), N > 0, B >= A+5000 ), x, [x]).
:- table squares/2, shared_squares/2 as shared.
squares(X, Y) :- between(1, 500, X), Y is X*X.
shared_squares(X, Y) :- between(1, 500, X), Y is X*X.
law(( statistics(table_space_used, A), forall(squares(_, _), true), statistics(table_space_used, B), B > A ), x, [x]).
law(( statistics(shared_table_space_used, A), forall(shared_squares(_, _), true), statistics(shared_table_space_used, B), B > A ),
    x, [x]).
law(statistics(no_such_key, _), x, raises(domain_error(statistics_key, no_such_key))).

:- initialization(( check_laws(measurements), halt )).
