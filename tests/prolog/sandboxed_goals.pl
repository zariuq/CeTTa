% What library(sandbox) says of goals. The library looks into the clauses of the
% predicates that a goal calls; what it cannot look into it has to know.
:- use_module(laws).
:- dynamic law/3.
:- discontiguous law/3.

:- use_module(library(sandbox)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(aggregate)).
:- use_module(library(debug)).
:- use_module(library(error)).
:- use_module(library(gensym)).
:- use_module(library(intercept)).
:- use_module(library(solution_sequences)).
:- use_module(library(strings)).
:- use_module(library(when)).
:- use_module(library(yall)).

p(X) :- X > 0.
bad(X) :- shell(X).
key(D, V) :- V = D.a.
changed(D, V) :- V = D.put(b, 1).
unknown_function(D, V) :- V = D.f(1).

% safe, refused, unknown (a goal that is not known yet), missing (no such predicate)
verdict(Goal, V) :-
    catch(( safe_goal(Goal), V = safe ), error(Error, _), kind(Error, V)).
kind(permission_error(call, sandboxed, _), refused).
kind(instantiation_error, unknown).
kind(existence_error(procedure, _), missing).

verdicts(Goals, Vs) :- findall(V, ( member(G, Goals), verdict(G, V) ), Vs).
all(V, Goals) :- verdicts(Goals, Vs), forall(member(W, Vs), W == V), length(Goals, N), length(Vs, N).

% control
law(all(safe, [once(p(1)), ignore(p(1)), not(p(1)), \+ p(1), forall(p(1), p(2)), findall(X, p(X), _),
               findall(X, p(X), _, []), call(p, 1), call(once(p(1)))]), -, [-]).
law(all(refused, [once(shell(ls)), ignore(shell(ls)), not(shell(ls)), forall(shell(ls), true), forall(true, shell(ls)),
                  findall(_, shell(ls), _, []), once(bad(ls)), forall(p(1), bad(ls))]), -, [-]).
law(all(unknown, [once(_), ignore(_), not(_), forall(_, true), forall(true, _), findall(_, _, _, _), call(ignore, shell(ls))]), -, [-]).
law(all(missing, [once(no_such_goal), forall(true, no_such_goal), ignore(no_such_goal)]), -, [-]).

% goals that wait
law(all(safe, [dif(_, a), freeze(_, true), freeze(_, p(1)), when(ground(_), p(1)), when(nonvar(_), true)]), -, [-]).
law(all(refused, [freeze(_, shell(ls)), when(ground(_), shell(ls)), freeze(_, bad(ls))]), -, [-]).
law(all(unknown, [freeze(_, _), when(_, _), when(ground(_), _)]), -, [-]).

% types
law(all(safe, [must_be(integer, _), must_be(list(integer), _), must_be(_, _), is_of_type(boolean, _), current_type(_, _, _)]),
    -, [-]).

% terms and text
law(all(safe, [copy_term(_, _, _), strip_module(_, _, _), default_module(user, _), dcg_translate_rule((a --> b), _),
               stream_position_data(line_count, _, _), term_string(_, _), term_string(_, f(_), []),
               string_lines(_, _), dedent_lines(_, _, []), gensym(a, _)]), -, [-]).
law(all(refused, [term_string(_, f(_), [portray_goal(shell)])]), -, [-]).
law(all(unknown, [term_string(_, f(_), _)]), -, [-]).

% text that calls goals
law(all(safe, [format("a~n"), format("~w", [a]), format("~w", _), print_message(silent, format("~w", [a])), print_message(silent, a),
               print_message(silent, f(_))]), -, [-]).
law(all(refused, [format("~@", [shell(ls)]), print_message(silent, format("~@", [shell(ls)]))]), -, [-]).
law(all(unknown, [format(_), format("~@", [_]), print_message(silent, _), print_message(silent, format(_, _))]), -, [-]).

% libraries
law(all(safe, [aggregate_all(count, p(_), _), aggregate_all(max(X), p(X), _), aggregate_all(count, p(_), _), foreach(p(X), p(X)),
               assertion(p(1)), findnsols(2, X, p(X), _), limit(1, p(_)), order_by([asc(X)], p(X)), intercept(p(1), _, p(2)),
               intercept(p(1), _, p, 2), intercept_all(X, p(1), X, _), send_signal(a)]), -, [-]).
law(all(refused, [aggregate_all(count, shell(_), _), foreach(shell(ls), true), foreach(true, shell(ls)), assertion(shell(ls)),
                  findnsols(2, _, shell(ls), _), limit(1, shell(ls)), intercept(shell(ls), _, true), intercept(true, _, shell(ls)),
                  intercept(true, _, shell, ls)]), -, [-]).
law(all(unknown, [aggregate_all(count, _, _), foreach(_, true), assertion(_), limit(1, _)]), -, [-]).

% lambda expressions
law(all(safe, [maplist([X]>>(X > 1), [2]), maplist([X, Y]>>(Y is X*2), [1], _), maplist({X}/[Y]>>(X = Y), [1]), call([X]>>p(X), 1),
               foldl([X, A, B]>>(B is A+X), [1], 0, _)]), -, [-]).
law(all(refused, [maplist([X]>>shell(X), [ls]), maplist([X]>>bad(X), [ls]), call([_]>>shell(ls), 1), call({_}/shell(ls))]), -, [-]).
law(all(unknown, [maplist([_]>>_, [1])]), -, [-]).

% functions on dicts
law(all(safe, [key(_, _), changed(_, _)]), -, [-]).
law(all(unknown, [unknown_function(_, _), '.'(_, _, _)]), -, [-]).

% what is known of a predicate
law(all(safe, [predicate_property(p(_), dynamic), predicate_property(append(_, _, _), _)]), -, [-]).
law(all(refused, [predicate_property(_:p(_), _), predicate_property(system:p(_), _)]), -, [-]).

% nothing else became safe
law(all(refused, [shell(ls), shell(ls, _), open(f, read, _), halt, assertz(system:a), b_setval(a, 1), nb_setval(a, 1), delete_file(f),
                  getenv(a, _), consult(f), tmp_file(a, _), b_setval('$handlers_of_signals', [])]), -, [-]).

% Inspection leaves the original goal unbound. Checked calls retain all
% solutions in order, even when two of them have the same value.
choose(G) :- call(G).
even(0).
even(N) :- N>0,M is N-1,odd(M).
odd(N) :- N>0,M is N-1,even(M).
double(X,Y) :- Y is X+X.
law((safe_goal(even(X)),var(X)),x,[x]).
law(safe_call(even(6)),x,[x]).
law(safe_call(odd(6)),x,[]).
law(safe_call(member(X,[2,4,2])),X,[2,4,2]).
law(safe_call(maplist(double,[1,3],Ys)),Ys,[[2,6]]).
law(safe_call(choose(choose(p(2)))),x,[x]).
law(verdict(choose(_),V),V,[unknown]).
law(verdict(call(once,true),V),V,[unknown]).
law(safe_call(once(member(X,[2,4,2]))),X,[2]).

:- initialization(( check_laws(sandboxed_goals), halt )).
