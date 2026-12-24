% Where the parts of a term stand in its text, what expansion makes of terms
% and goals, the order of terms, and tests on lists.
:- use_module(laws).
:- use_module(library(prolog_versions)).
:- use_module(library(solution_sequences)).
:- use_module(library(option)).
:- use_module(library(pairs)).
:- use_module(library(terms)).
:- discontiguous law/3.
:- multifile user:goal_expansion/2, user:term_expansion/2.
:- dynamic user:goal_expansion/2, user:term_expansion/2, expanding/0.

read_at(Text, T, P) :- term_string_at(Text, T, P).
term_string_at(Text, T, P) :-
    setup_call_cleanup(open_string(Text, S), read_term(S, T, [subterm_positions(P)]), close(S)).
law(read_at("foo(X, bar).", _, P), P, [term_position(0, 11, 0, 3, [4-5, 7-10])]).
law(read_at("a + b * c.", _, P), P,
    [term_position(0, 9, 2, 3, [0-1, term_position(4, 9, 6, 7, [4-5, 8-9])])]).
law(read_at("- 1.", _, P), P, [term_position(0, 3, 0, 1, [2-3])]).
law(read_at("- a.", _, P), P, [term_position(0, 3, 0, 1, [2-3])]).
law(read_at("[a, b|T].", _, P), P, [list_position(0, 8, [1-2, 4-5], 6-7)]).
law(read_at("[a].", _, P), P, [list_position(0, 3, [1-2], none)]).
law(read_at("[].", _, P), P, [0-2]).
law(read_at("{a, b}.", _, P), P, [brace_term_position(0, 6, term_position(1, 5, 2, 3, [1-2, 4-5]))]).
law(read_at("{}.", _, P), P, [0-2]).
law(read_at("\"text\".", _, P), P, [string_position(0, 6)]).
law(read_at("'quoted atom'.", _, P), P, [0-13]).
law(read_at("(a).", _, P), P, [parentheses_term_position(0, 3, 1-2)]).
law(read_at("((a, b)).", _, P), P,
    [parentheses_term_position(0, 8, parentheses_term_position(1, 7, term_position(2, 6, 3, 4, [2-3, 5-6])))]).
law(read_at("f((a, b)).", _, P), P,
    [term_position(0, 9, 0, 1, [parentheses_term_position(2, 8, term_position(3, 7, 4, 5, [3-4, 6-7]))])]).
law(read_at("_{a:1, b:x}.", _, P), P,
    [dict_position(0, 11, 0, 1, [key_value_position(2, 5, 3, 4, a, 2-3, 4-5), key_value_position(7, 10, 8, 9, b, 7-8, 9-10)])]).
law(read_at("  a  :-  b  .", _, P), P, [term_position(2, 10, 5, 7, [2-3, 9-10])]).
law(read_at("a - (-1).", _, P), P,
     [term_position(0, 8, 2, 3, [0-1, parentheses_term_position(4, 8, 5-7)])]).
law(read_at("dynamic foo/1.", _, P), P,
    [term_position(0, 13, 0, 7, [term_position(8, 13, 11, 12, [8-11, 12-13])])]).
law(read_at("% comment\nfoo.", _, P), P, [10-13]).
law(read_at("X = `ab`.", _, P), P, [term_position(0, 8, 2, 3, [0-1, string_position(4, 8)])]).
law((term_to_atom(T, 'f(X, Y, X)'), T = f(A, B, C)), A-B-C, [A-_-A]).
law((read_term_from_atom('f(X, Y)', T, [])), T, [f(_, _)]).
law((term_string(T, "p(X, Y, X)"), term_variables(T, L), length(L, N)), N, [2]).

user:goal_expansion(old(X), new(X)) :- expanding.
user:goal_expansion(twice(G), (G, G)) :- expanding.
user:goal_expansion(up(N), up(M)) :- expanding, N < 3, M is N+1.
user:term_expansion(fact_of(L), Fs) :- expanding, findall(f(X), member(X, L), Fs).
user:term_expansion(gone, []) :- expanding.
with_expansion(G) :- setup_call_cleanup(assertz(expanding), G, retractall(expanding)).
:- meta_predicate wraps(0, ?), adds(2, ?).
wraps(_, _).
adds(_, _).
law(with_expansion(expand_goal(old(1), G)), G, [new(1)]).
law(with_expansion(expand_goal((old(1), \+ old(2) ; a -> old(3)), G)), G, [(new(1), \+new(2);a->new(3))]).
law(with_expansion(expand_goal(twice(old(1)), G)), G, [(new(1), new(1))]).
law(with_expansion(expand_goal(up(0), G)), G, [up(3)]).
law(with_expansion(expand_goal(wraps(old(1), old(1)), G)), G, [wraps(new(1), old(1))]).
law(with_expansion(expand_goal(findall(X, old(X), L), G)), G-X-L, [findall(A, new(A), B)-A-B]).
law(with_expansion(expand_goal(user:old(1), G)), G, [user:new(1)]).
law(with_expansion(expand_goal(G0, G)), G0-G, [A-A]).
law(with_expansion(expand_goal(call(old(1)), G)), G, [call(new(1))]).
law(with_expansion(expand_goal(forall(old(1), old(2)), G)), G, [forall(new(1), new(2))]).
law(with_expansion(expand_term(fact_of([1, 2]), T)), T, [[f(1), f(2)]]).
law(with_expansion(expand_term(gone, T)), T, [[]]).
law(with_expansion(expand_term(other, T)), T, [other]).
law(with_expansion(expand_term((a :- old(1)), T)), T, [(a:-new(1))]).
law(with_expansion(expand_term((a --> b, "c"), T)), T,
    [[(:-non_terminal(user:a/2)), (a(A, B):-b(A, C), C=[99|B])]]).
law(with_expansion(expand_term(_, _)), x, [x]).
law(expand_goal(old(1), G), G, [old(1)]).

law(sort(0, @>=, [1, 3, 2, 3], L), L, [[3, 3, 2, 1]]).
law(sort(0, @=<, [1, 3, 2, 3], L), L, [[1, 2, 3, 3]]).
law(sort(0, @<, [1, 3, 2, 3], L), L, [[1, 2, 3]]).
law(sort(0, @>, [1, 3, 2, 3], L), L, [[3, 2, 1]]).
law(sort(1, @<, [f(2, a), f(1, b), f(2, c)], L), L, [[f(1, b), f(2, a)]]).
law(sort(1, @=<, [f(2, a), f(1, b), f(2, c)], L), L, [[f(1, b), f(2, a), f(2, c)]]).
law(sort(2, @>=, [f(2, a), f(1, b), f(2, c)], L), L, [[f(2, c), f(1, b), f(2, a)]]).
law(sort(3, @<, [f(2, a)], _), x, raises(existence_error(argument, 3, f(2, a)))).
law(sort(1, @<, [a], _), x, raises(type_error(compound, a))).
law(sort(a, @<, [a], _), x, raises(type_error(compound, a))).
law(sort(-1, @<, [a], _), x, raises(domain_error(not_less_than_one, -1))).
law(sort(0, foo, [a], _), x, raises(domain_error(order, foo))).
law(sort(0, _, [a], _), x, raises(instantiation_error)).
law(sort(0, @<, [a|_], _), x, raises(instantiation_error)).
law(sort(0, @<, foo, _), x, raises(type_error(list, foo))).
law(predsort([O, A, B]>>compare(O, A, B), [c, a, b, a], L), L, [[a, b, c]]).
law(predsort([>, _, _]>>true, [a, b, c], L), L, [[c, b, a]]).
law(predsort([_, _, _]>>fail, [a, b], _), x, []).
law(msort([b, 1, a, 2.0, "s", f(x), 1.0, 1], L), L, [[1.0, 1, 1, 2.0, "s", a, b, f(x)]]).
law(list_to_set([a, B, a, B, _, 1, 1.0], S), S, [[a, _, _, 1, 1.0]]).
law(('$skip_list'(N, [a, b|foo], R)), N-R, [2-foo]).
law(('$skip_list'(N, [a, b], R)), N-R, [2-[]]).
law(('$skip_list'(N, foo, R)), N-R, [0-foo]).

law(subsumes_chk(f(_), f(a)), x, [x]).
law((term_subsumer(f(a, b), f(c, b), G)), G, [f(_, b)]).
law((mapargs([X, Y]>>(Y = g(X)), f(1, 2), T)), T, [f(g(1), g(2))]).
law((mapsubterms([1, one]>>true, f(1, [1, 2]), T)), T, [f(one, [one, 2])]).
law((foldsubterms([X, N0, N]>>(integer(X), N is N0+X), f(1, [2, g(3)]), 0, S)), S, [6]).
law((same_functor(f(_), T)), T, [f(_)]).
law((same_functor(f(a), T, N, A)), T-N-A, [f(_)-f-1]).

law(cmp_versions(<, '1.2', '1.10'), x, [x]).
law(cmp_versions(>=, '1.2', '1.2.0'), x, [x]).
law(cmp_versions(=, '1.2', '1.2'), x, [x]).
law(cmp_versions(>, '1.2-rc1', '1.2'), x, raises(domain_error(version_string, '1.2-rc1'))).

law(findall(X, limit(2, member(X, [a, b, c])), L), L, [[a, b]]).
law(findall(X, offset(1, member(X, [a, b, c])), L), L, [[b, c]]).
law(findall(X, limit(1, offset(1, member(X, [a, b, c]))), L), L, [[b]]).
law(findall(X, distinct(X, member(X, [b, a, b])), L), L, [[b, a]]).
law(findall(X-Y, distinct(X, member(X-Y, [b-1, a-2, b-3])), L), L, [[b-1, a-2]]).
law(findall(X, order_by([asc(X)], member(X, [b, a, c])), L), L, [[a, b, c]]).
law(findall(X-Y, order_by([desc(X), asc(Y)], member(X-Y, [1-b, 2-a, 1-a])), L), L, [[2-a, 1-a, 1-b]]).
law(findall(N-X, call_nth(member(X, [a, b, c]), N), L), L, [[1-a, 2-b, 3-c]]).
law(findall(X, call_nth(member(X, [a, b, c]), 2), L), L, [[b]]).
law(findall(X, reduced(X, member(X, [a, b, a])), L), L, raises(existence_error(procedure, reduced/2))).
law(order_by([foo(x)], true), x, raises(domain_error(order_specifier, foo(x)))).
law(order_by([asc(a)], true), x, [x]).
law(limit(a, true), x, raises(type_error(evaluable, a/0))).
law(limit(-1, true), x, []).
law(limit(_, true), x, raises(instantiation_error)).
law(call_nth(true, 0), x, raises(domain_error(not_less_than_one, 0))).
law(call_nth(true, -1), x, raises(domain_error(not_less_than_one, -1))).
law(call_nth(true, a), x, raises(type_error(integer, a))).

law(option(a(X), [b(1), a(2)]), X, [2]).
law(option(a(X), [a=2]), X, [2]).
law(option(a(X), [b(1)], none), X, [none]).
law(option(a(X), [b(1)]), X, []).
law(select_option(a(X), [b(1), a(2)], R), X-R, [2-[b(1)]]).
law(select_option(a(X), [b(1)], R, none), X-R, [none-[b(1)]]).
law(merge_options([a(1)], [a(2), b(3)], L), L, [[a(1), b(3)]]).
law(option(a(X), _{a:2}), X, [2]).
law(meta_options([X]>>(X == g), user:[g(foo), h(bar)], L), L, [[g(user:foo), h(bar)]]).

% A sweep gives up most of the names that nobody holds, and no other.
names(Prefix, N) :- aggregate_all(count, ( current_atom(A), sub_atom(A, 0, _, _, Prefix) ), N).
make_names(Prefix, N) :- forall(between(1, N, I), atom_concat(Prefix, I, _)).
law(( make_names(swept_, 3000), garbage_collect, garbage_collect_atoms, names(swept_, N),
      ( N < 1500 -> R = most ; R = N ) ), R, [most]).
law(( numlist(1, 3000, Is), maplist(atom_concat(kept_), Is, As), garbage_collect, garbage_collect_atoms,
      names(kept_, N), ( N >= 3000, As = [_|_] -> R = held ; R = N ) ), R, [held]).
law(( atom_concat(late_, 1, A), garbage_collect_atoms, current_atom(B), B == A ), yes, [yes]).
law(( atom_concat(cyclic_, 1, A), X = f(X,A), garbage_collect_atoms, current_atom(B), X = f(_,B) ), yes, [yes]).
law(( atom_concat(waiting_, 1, A), freeze(V, V == A), garbage_collect_atoms, names(waiting_, N),
      frozen(V, _), ( N >= 2 -> R = held ; R = N ) ), R, [held]).
law(( atom_concat(stored_, 1, A), nb_setval(name, g(A)), garbage_collect_atoms, names(stored_, N),
      nb_getval(name, g(_)), ( N >= 2 -> R = held ; R = N ) ), R, [held]).

% The length of a list, and a term as its name and arguments. The parts are
% those of the term itself. A list that ends is judged before its length.
law(length([_, _], N), N, [2]).
law(length([a], 100000000000000000000), x, []).
law(length(a, 100000000000000000000), x, raises(type_error(list, a))).
law(length([a|b], _), x, raises(type_error(list, [a|b]))).
law(length([a], b), x, raises(type_error(integer, b))).
law(length([a], -1), x, raises(domain_error(not_less_than_zero, -1))).
law((X = [a|X], length(X, _)), x, raises(type_error(list, _))).
law((freeze(N, N == 2), length([a, b], N)), N, [2]).
law((freeze(N, N == 3), length([a, b], N)), N, []).
law(compound_name_arity(f(a, _), F, N), F-N, [f-2]).
law(compound_name_arity([a], F, N), F-N, ['[|]'-2]).
law(compound_name_arity(f(X, Y), Y, X), X-Y, [2-f]).
law(compound_name_arity(T, f, 0), T, [f()]).
law(compound_name_arguments(f(x), _, a), x, raises(type_error(list, a))).
law(compound_name_arguments(f(x), _, [a|b]), x, []).
law(compound_name_arguments(f(x), _, [x|b]), x, raises(type_error(list, b))).
law((X = [a|X], compound_name_arguments(_, f, X)), x, raises(type_error(list, _))).
law((T = f(g(1), h), compound_name_arguments(T, _, [A|_]), setarg(1, A, 2)), T, [f(g(2), h)]).
law((L = [g(1)], compound_name_arguments(T, f, L), arg(1, T, A), setarg(1, A, 2)), L, [[g(2)]]).
law((T = f(1), compound_name_arguments(T, _, L), setarg(1, T, 2)), L-T, [[1]-f(2)]).
law((L = [g(1)], T =.. [f|L], setarg(1, T, x)), L-T, [[g(1)]-f(x)]).
:- initialization(( check_laws(terms), halt )).
