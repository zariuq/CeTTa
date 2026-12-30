% The profiler: how often each predicate is called, from where, and how its calls end.
:- use_module(laws).
:- use_module(library(prolog_profile)).
:- use_module(library(lists)).
:- discontiguous law/3.

nrev([], []).
nrev([H|T], R) :- nrev(T, RT), app(RT, [H], R).
app([], L, L).
app([H|T], L, [H|R]) :- app(T, L, R).
q(1).
q(2).
q(3).
third :- q(X), X > 2, !.
beyond :- q(X), X > 5.
beyond.
even(0).
even(N) :- N > 0, M is N-1, odd(M).
odd(N) :- N > 0, M is N-1, even(M).
sinks(0) :- throw(sunk).
sinks(N) :- M is N-1, sinks(M).
rescued :- catch(sinks(3), _, true), q(3).
retried :- q(X), catch(( q(Y), Y >= X, throw(y(Y)) ), y(Z), true), Z > 1, !.
turns(0) :- !.
turns(N) :- M is N-1, turns(M).
both(X) :- q(X), turns(X).

% What is known of Predicate when Goal has run: its calls, retries and exits.
counted(Goal, Predicate, C-R-E) :-
    ignore(catch(with_output_to(string(_), profile(Goal)), _, true)), counts(Predicate, C-R-E).
counts(Predicate, C-R-E) :-
    (   profile_procedure_data(Predicate, Node)
    ->  get_dict(call, Node, C), get_dict(redo, Node, R), get_dict(exit, Node, E)
    ;   C = 0, R = 0, E = 0
    ).
caller(Goal, Predicate, From, N) :-
    counted(Goal, Predicate, _), profile_procedure_data(Predicate, Node), get_dict(callers, Node, Callers),
    findall(C, ( member(node(P, _, _, _, C, _, _, _), Callers), P = From ), Cs), sum_list(Cs, N).

law(( member(P, [nrev/2, app/3]), counted(nrev([a,b,c], _), P, N) ), N, [1-0-1, 3-0-3]).
law(caller(nrev([a,b,c], _), nrev/2, '<recursive>', N), N, [3]).
law(caller(nrev([a,b,c], _), app/3, user:nrev/2, N), N, [3]).
law(( member(P, [third/0, q/1]), counted(( third, third ), P, N) ), N, [2-0-2, 2-4-6]).
law(( member(P, [beyond/0, q/1]), counted(beyond, P, N) ), N, [1-0-1, 1-2-3]).
law(( member(P, [even/1, odd/1]), counted(even(4), P, N) ), N, [3-0-3, 2-0-2]).
law(counted(third, beyond/0, N), N, [0-0-0]).
% A call that is left by an exception has ended as well, and the caller of catch/3 goes on.
law(( member(P, [sinks/1, q/1, rescued/0]), counted(rescued, P, N) ), N, [1-0-1, 1-0-1, 1-0-1]).
law(( member(P, [q/1, retried/0]), counted(retried, P, N) ), N, [3-2-5, 1-0-1]).
law(caller(rescued, q/1, user:rescued/0, N), N, [1]).

% However the goal ends, the profiler is off after it.
law(( member(G, [true, fail, throw(x)]), ignore(catch(with_output_to(string(_), profile(G)), _, true)), profiler(P, P) ),
    P, [false, false, false]).
law(( catch(with_output_to(string(_), profile(( q(_), throw(x) ))), E, true), counts(q/1, N) ), E-N, [x-(1-0-1)]).
law(( profiler(_, walltime), profiler(P, false) ), P, [walltime]).
law(( reset_profiler, profile_data(D), get_dict(nodes, D, N) ), N, [[]]).
law(( counted(third, third/0, _), reset_profiler, counts(third/0, N) ), N, [0-0-0]).
% The debugger's flag stays the program's own.
law(( with_output_to(string(_), profile(( current_prolog_flag(debug, D), nb_setval(profiles, D) ))), nb_getval(profiles, V) ),
    V, [false]).

% It is one thread that is profiled.
law(( thread_create(turns(3000), T), counted(( turns(10), thread_join(T) ), turns/1, N) ), N, [1-0-1]).
law(( thread_self(Me), thread_create(( counted(turns(100), turns/1, N0), thread_send_message(Me, n(N0)) ), T),
      turns(5000), thread_join(T), thread_get_message(n(N)) ), N, [1-0-1]).
law(( thread_self(Me), profiler(_, cputime),
      thread_create(( catch(profiler(_, cputime), error(E0, _), true), arg(1, E0, A), thread_send_message(Me, e(A)) ), T),
      thread_join(T), profiler(_, false), thread_get_message(e(E)) ), E, [profile]).

% The time adds up: what the predicates took themselves is no more than all.
law(( counted(nrev([a,b,c,d,e], _), nrev/2, _), profile_data(D), get_dict(summary, D, S), get_dict(ticks, S, All),
      get_dict(nodes, D, Ns), findall(T, ( member(N, Ns), get_dict(ticks_self, N, T) ), Ts), sum_list(Ts, Sum),
      ( All > 0, Sum =< All -> R = yes ; R = All-Sum ) ), R, [yes]).
law(( counted(both(_), both/1, _), profile_procedure_data(both/1, N), get_dict(ticks_siblings, N, B),
      ( B > 0 -> R = yes ; R = B ) ), R, [yes]).
law(( with_output_to(string(S), profile(third, [top(1), cumulative(true)])), split_string(S, "\n", "", Ls),
      include([L]>>sub_string(L, _, _, _, "third/0"), Ls, Found), length(Found, N) ), N, [1]).

law(profiler(_, slow), x, raises(domain_error(profile_status, slow))).
law(profiler(_, _), x, raises(instantiation_error)).
law(profiler(_, 1), x, raises(type_error(atom, 1))).
law(profiler(true, false), x, []).
law(( member(O, [time(x), exact(z), sample_rate(0), ports(q)]), catch(profile(true, [O]), error(type_error(_, X), _), true) ),
    X, [x, z, 0, q]).

:- initialization((check_laws(profiles), halt)).
