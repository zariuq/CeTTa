% What library files that look at programs ask the system: facts about a
% predicate, what a clause refers to, the place of a predicate, names that are
% nearly there, and where the program reads.
:- use_module(laws).
:- use_module(library(lists), [append/3, member/2]).
:- use_module(library(filesex)).
:- discontiguous law/3.

p(1). p(2).
p(X) :- mp(true, X).
:- meta_predicate mp(0, ?), tr(+, :).
mp(_, _).
tr(_, _).
:- dynamic d1/1.
:- multifile mf/1.
mf(1).
:- discontiguous dc/1.
dc(1).
calls_nothing(X) :- undefined_one(X).

% Marks are 0 or 1, and other facts are there or fail.
facts(Head, Keys, Facts) :-
    findall(Key=Value, ( member(Key, Keys), '$get_predicate_attribute'(Head, Key, Value) ), Facts).
law(facts(p(_), [defined, system, (dynamic), (multifile), foreign, imported, number_of_clauses, number_of_rules], F), F,
    [[defined=1, system=0, (dynamic)=0, (multifile)=0, foreign=0, number_of_clauses=3, number_of_rules=1]]).
law(facts(mp(_, _), [defined, transparent, (meta_predicate)], F), F,
    [[defined=1, transparent=1, (meta_predicate)=mp(0, ?)]]).
law(facts(d1(_), [defined, (dynamic), number_of_clauses], F), F, [[defined=1, (dynamic)=1, number_of_clauses=0]]).
law(facts(mf(_), [(multifile), (discontiguous)], F), F, [[(multifile)=1, (discontiguous)=0]]).
law(facts(dc(_), [(multifile), (discontiguous)], F), F, [[(multifile)=0, (discontiguous)=1]]).
law(facts(append(_, _, _), [defined, imported], F), F, [[defined=1, imported=lists]]).
law(facts(atom_length(_, _), [defined, system, foreign], F), F, [[defined=1, system=1, foreign=1]]).
law(facts(nosuch(_), [defined, system, (dynamic), imported, number_of_clauses], F), F, [[]]).
law(facts(lists:append(_, _, _), [defined, exported, imported], F), F, [[defined=1, exported=1]]).
law(facts(lists:nosuch(_), [defined, exported], F), F, [[]]).
law('$get_predicate_attribute'(p(_), defined, 0), x, []).
law('$get_predicate_attribute'(p(_), _, _), x, raises(instantiation_error)).
law('$get_predicate_attribute'(p(_), 1, _), x, raises(type_error(atom, 1))).
law('$get_predicate_attribute'(p(_), no_such_key, _), x, raises(domain_error(predicate_property, no_such_key))).
law('$get_predicate_attribute'(_, defined, _), x, []).
law('$get_predicate_attribute'(1, defined, _), x, []).
% A question loads no library.
law(( findall(D, '$get_predicate_attribute'(string_lines(_, _), defined, D), L),
      ( current_module(strings) -> M = there ; M = away ) ), L-M, [[]-away]).
% Nor does it one that the program names: what that promises is known, but not defined.
:- autoload(library(heaps), [heap_size/2]).
unloaded(Goal, Term, Term-M) :- findall(Term, Goal, Terms), ( current_module(heaps) -> M = there ; M = away ), member(Term, Terms).
law(unloaded('$get_predicate_attribute'(heap_size(_, _), defined, D), D, A), A, [0-away]).
law(unloaded('$get_predicate_attribute'(heap_size(_, _), (dynamic), D), D, A), A, [0-away]).
law(unloaded('$get_predicate_attribute'(heap_size(_, _), imported, M), M, A), A, []).
law(unloaded('$get_predicate_attribute'(elsewhere:heap_size(_, _), imported, M), M, A), A, [user-away]).
law(unloaded('$get_predicate_attribute'(lists:heap_size(_, _), defined, D), D, A), A, []).
law(unloaded('$get_predicate_attribute'(heap_size(_, _), number_of_clauses, N), N, A), A, []).
law(unloaded('$defined_predicate'(heap_size(_, _)), x, A), A, []).
law(unloaded('$c_current_predicate'(N, heap_size(_, _)), N, A), A, [heap_size-away]).
law(unloaded('$c_current_predicate'(_, elsewhere:heap_size(_, _)), x, A), A, []).
law(unloaded('$flushed_predicate'(heap_size(_, _)), x, A), A, []).
law(facts(p(_), [trace], F), F, [[trace=1]]).
law(( '$hide'(tr/2), facts(tr(_, _), [trace], F) ), F, [[trace=0]]).

% What a module defines or imports itself.
law('$c_current_predicate'(_, p(_)), x, [x]).
law('$c_current_predicate'(_, append(_, _, _)), x, [x]).
law('$c_current_predicate'(_, atom_length(_, _)), x, []).
law('$c_current_predicate'(_, system:atom_length(_, _)), x, [x]).
law('$c_current_predicate'(_, nosuch(_)), x, []).
law('$c_current_predicate'(N, p(_)), N, [p]).
law(( '$c_current_predicate'(mp, H), H = mp(_, _) ), H, [mp(_, _)]).

% The same question in the middle of the file that defines the predicate.
:- dynamic then/1.
now_there(Name, Head) :- ( '$flushed_predicate'(Head) -> A = yes ; A = no ), assertz(then(Name-A)).
:- now_there(before, later(_)).
later(1).
:- now_there(after, later(_)).
law(findall(X, then(X), L), L, [[before-no, after-yes]]).
law(findall(H, ( member(H, [p(_), mp(_, _), d1(_), mf(_), dc(_), append(_, _, _), lists:append(_, _, _), system:atom_length(_, _), nowhere:lists:append(_, _, _)]), '$flushed_predicate'(H) ), L), L,
    [[p(_), mp(_, _), d1(_), mf(_), dc(_), append(_, _, _), lists:append(_, _, _), system:atom_length(_, _), nowhere:lists:append(_, _, _)]]).
law(( member(H, [nosuch(_), atom_length(_, _), undefined_one(_), partition(_, _, _, _), lists:nosuch(_), nowhere:p(_), system:p(_), p, p/1, (p(_), p(_)), [], [a], _:p(_), 1:p(_)]), '$flushed_predicate'(H) ), H, []).
law('$flushed_predicate'(_), x, raises(instantiation_error)).
law('$flushed_predicate'(1), x, raises(type_error(callable, 1))).
law('$flushed_predicate'(lists:"s"), x, raises(type_error(callable, lists:"s"))).

place(Head, Name) :- '$predicate_source_location'(Head, File:Line), file_base_name(File, Base), atomic_list_concat([Base, :, Line], Name).
law(place(p(_), P), P, ['library_support.pl:9']).
law(place(mp(_, _), P), P, ['library_support.pl:12']).
law(place(atom_length(_, _), P), P, []).
law(place(nosuch(_), P), P, []).

% What a clause has or calls.
c1(foo, "str", 12, f(bar), X) :- p(X), lists:append(X, _, _), Y = g(h(k)), dc(Y), \+ nono, ( aa -> bb ; cc ), atom_length(abc, _).
refers(What) :- nth_clause(c1(_, _, _, _, _), 1, Clause), '$xr_member'(Clause, What).
law(refers(foo), x, [x]).
law(refers(bar), x, [x]).
law(refers(abc), x, [x]).
law(refers(k), x, [x]).
law(refers(f(_)), x, [x]).
law(refers(g(_)), x, [x]).
law(refers(h(_)), x, [x]).
law(refers(user:p(_)), x, [x]).
law(refers(user:p(anything)), x, [x]).
law(refers(lists:append(_, _, _)), x, [x]).
law(refers(system:atom_length(_, _)), x, [x]).
law(refers(user:nono), x, [x]).
law(refers(user:cc), x, [x]).
law(refers(p), x, []).
law(refers(p(_)), x, []).
law(refers(user:append(_, _, _)), x, [x]).
law(refers(user:mp(_, _)), x, []).
law(refers(12), x, []).
law(refers("str"), x, []).
law(refers(nosuch), x, []).
law(refers(aa), x, []).
law(refers(lists:p(_)), x, []).
law(refers(system:p(_)), x, []).
law(refers(user:_), x, []).
law(refers(_:p(_)), x, []).
law(( findall(W, refers(W), L), S = [foo, f(_), bar, p(_), lists:append(_, _, _), dc(_), aa, system:atom_length(_, _)], findall(W, ( member(W, S), \+ ( member(V, L), V =@= W ) ), Missing) ), Missing, [[]]).
law('$xr_member'(_, foo), x, raises(instantiation_error)).
law('$xr_member'(foo, foo), x, raises(type_error(db_reference, foo))).

% The goal under its quantifiers, and its variables that they leave free.
law('$free_variable_set'(X^f(X, Y, Z, Y), G, V), X-Y-Z-G-V, [X1-Y1-Z1-f(X1, Y1, Z1, Y1)-v(Y1, Z1)]).
law('$free_variable_set'(m:(X^(n:(Y^f(X, Y, Z)))), G, V), X-Y-Z-G-V, [X1-Y1-Z1-(n:f(X1, Y1, Z1))-v(Z1)]).
law('$free_variable_set'(g(X, _)^(f(X), Y^h(Y)), G, V), X-Y-G-V, [X1-Y1-(f(X1), Y1^h(Y1))-v(Y1)]).
law('$free_variable_set'(X^f(X), G, V), X-G-V, [X1-f(X1)-v]).
law('$free_variable_set'(f(X), G, V), X-G-V, [X1-f(X1)-v(X1)]).
law('$free_variable_set'(X^f(X, _), _, w), X, []).

law(( member(A, [abc, 'A', 'a b', [], {}, ;, ',', '|', !, +, '', aB, 'a.b', '_a', '1a', (dynamic), 'don\'t', '\n', '.']),
      '$needs_quotes'(A) ), A, ['A', 'a b', [], ',', '|', '', 'a.b', '_a', '1a', 'don\'t', '\n']).
law('$needs_quotes'(_), x, raises(instantiation_error)).
law('$needs_quotes'(1), x, raises(type_error(atom, 1))).

% Names of variables that say something, unlike _ and _X.
law(( member(N, ['X', '_X', '_', '__', '_x', '__X', x, '_1', '_G12', '', '_a1', '__1', 'X_']), '$is_named_var'(N) ), N,
    ['X', '_x', x, '', '_a1', 'X_']).
law('$is_named_var'(_), x, raises(instantiation_error)).
law('$is_named_var'(1), x, raises(type_error(atom, 1))).

zqpredicate(1). zqpredicate2(_) :- zqcalled(zqargument).
law(( '$atom_completions'(zqpred, L), msort(L, S) ), S, [[zqpred, zqpredicate, zqpredicate2]]).
law('$atom_completions'(zzqqzz, L), L, [[zzqqzz]]).

law(( '$current_typein_module'(Old), '$set_typein_module'(lists), '$current_typein_module'(New), '$set_typein_module'(Old) ),
    Old-New, [user-lists]).
law('$set_typein_module'(_), x, raises(instantiation_error)).
law('$set_typein_module'(1), x, raises(type_error(atom, 1))).

% The current input is set aside while something else is read.
aside(Goal) :- setup_call_cleanup('$push_input_context'(laws), Goal, '$pop_input_context').
contexts(N) :- '$input_context'(L), length(L, N).
law(( contexts(A), aside(contexts(B)), contexts(C), In is B-A, After is C-A ), In-After, [1-0]).
law(( open_string("a. b.", S), current_input(I0), aside(( set_input(S), read(X) )), current_input(I1), close(S),
      ( I0 == I1 -> R = same ; R = other ) ), X-R, [a-same]).
law(( open_string("a. b.", S), current_input(I0), set_input(S), '$push_input_context'(laws), set_input(I0), close(S),
      '$pop_input_context', current_input(I1), ( I0 == I1 -> R = same ; R = other ) ), R, [same]).
law('$push_input_context'(_), x, raises(instantiation_error)).
law('$push_input_context'(1), x, raises(type_error(atom, 1))).

:- initialization(( check_laws(library_support), halt )).
