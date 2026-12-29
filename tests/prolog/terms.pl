% Where the parts of a term stand in its text, what expansion makes of terms
% and goals, the order of terms, tests on lists, and the parts of a term.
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
law(( T = p(X,Y,Z,X), X = pair(A,B), Y = B, Z = pair(C,A),
      term_variables(T,L), L == [A,B,C] ),ok,[ok]).
law(( T = p(X,Y), ( X = pair(Y,A), term_variables(T,L), L == [Y,A], K=inside
                  ; term_variables(T,M), M == [X,Y], K=outside ) ),K,[inside,outside]).
law(( T = f(X,Z), X = g(T,Y), term_variables(T,Us), term_variables(X,Vs),
      Us == [Y,Z], Vs == [Z,Y] ),ok,[ok]).
law(( T = pair(X,Y), X = pair(Y,3), term_variables(T,[]) ),ok,[]).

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

% Comparing a pair of aliases must use the oldest member. A later
% comparison after retry sees three different classes again.
law(( functor(V,vars,3), V = vars(A,B,C), A @< B, B @< C,
      ( C=A, msort([f(B),f(C),f(A)],L), L == [f(A),f(A),f(B)], K=joined
      ; sort([C,A,B],S), S == [A,B,C], A @< B, B @< C, K=apart ) ), K,
    [joined,apart]).
law(( keysort([b-X,a-Y,b-Z],Rows), Rows == [a-Y,b-X,b-Z] ),ok,[ok]).

law(sort(0, @>=, [1, 3, 2, 3], L), L, [[3, 3, 2, 1]]).
law(sort(0, @=<, [1, 3, 2, 3], L), L, [[1, 2, 3, 3]]).
law(sort(0, @<, [1, 3, 2, 3], L), L, [[1, 2, 3]]).
law(sort(0, @>, [1, 3, 2, 3], L), L, [[3, 2, 1]]).
law((member(Order, [@<, @=<, @>, @>=]),
     call_cleanup(sort(0,Order,[1,2,2,3],List),D=done)), Order-List-D,
    [(@<)-[1,2,3]-done, (@=<)-[1,2,2,3]-done,
     (@>)-[3,2,1]-done, (@>=)-[3,2,2,1]-done]).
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
% A prefix and one trip round the cycle contain all distinct values.
law((X = [c,a,b,a|X], sort([d,c|X], S)), S, [[a,b,c,d]]).
law((X = [A,B,A|X], sort(X,[P,Q]), A \== B,
     (P == A -> Q == B ; P == B, Q == A)), ok, [ok]).
law((X = [X|X], sort(X,[Y]), Y == X), ok, [ok]).
law((X = [b,a|X], sort(0,@>,X,S)), S, [[b,a]]).
law((X = [f(3,x),f(3,y),f(1,b)|X], sort(1,@>,X,S)), S, [[f(3,x),f(1,b)]]).
law((X = [f(3,x),f(3,y),f(1,b)|X], sort(1,@<,[f(3,a)|X],S)), S, [[f(1,b),f(3,a)]]).
law((X = [b,a|X], catch(sort(0,@>=,X,_), error(type_error(list,T),_), T == X), nonvar(T)), ok, [ok]).
law((X = [a|X], catch(msort(X,_), error(type_error(list,T),_), T == X), nonvar(T)), ok, [ok]).
law((X = [a-1|X], catch(keysort(X,_), error(type_error(list,T),_), T == X), nonvar(T)), ok, [ok]).
law(list_to_set([a, B, a, B, _, 1, 1.0], S), S, [[a, _, _, 1, 1.0]]).
law(('$skip_list'(N, [a, b|foo], R)), N-R, [2-foo]).
law(('$skip_list'(N, [a, b], R)), N-R, [2-[]]).
law(('$skip_list'(N, foo, R)), N-R, [0-foo]).
law(( X = [X], must_be(list, X) ), ok, [ok]).
law(( X = [a|X], catch(must_be(list, X), error(type_error(list, Y), _), true),
      nonvar(Y), cyclic_term(Y) ), ok, [ok]).
law(( X = [a,b|X], must_be(list, X) ), ok, raises(type_error(list, [a,b|X]))).
law(( freeze(T, fail), must_be(list, [a|T]) ), ok, raises(instantiation_error)).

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
law((L = [a|_], length(L, N), N > 2, !), L-N, [[a, _, _]-3]).
law((L = [a|_], length(L, 3)), L, [[a, _, _]]).
law(length([a, b|_], 1), x, []).
law(length([a|T], T), T, []).
law((length(L, 2), L = [A|_], setarg(1, L, x)), A-L, [x-[x, _]]).
law((dif(L, [_]), length(L, N), N >= 2, !), N, [2]).
law(functor(T, f, 2), T, [f(_, _)]).
law(functor(_, f(x), a), x, raises(type_error(atomic, f(x)))).
law(functor(_, f(x), -1), x, raises(type_error(atomic, f(x)))).
law(functor(_, f, a), x, raises(type_error(integer, a))).
law(functor(_, f, -1180591620717411303424), x,
    raises(domain_error(not_less_than_zero, -1180591620717411303424))).
law(functor(_, f, 1180591620717411303424), x,
    raises(representation_error(size_t(1180591620717411303424)))).
law(compound_name_arity(_, f, 1180591620717411303424), x,
    raises(representation_error(size_t(1180591620717411303424)))).

% The cells of a term. A compound that is shared counts once, a number or a
% string every time.
law(term_size(f(a, _, 1), N), N, [4]).
law(term_size(f(), N), N, [1]).
law((X = g(a, b), term_size(f(X, X), N)), N, [6]).
law((X = [a|X], term_size(X, N)), N, [3]).
law(term_size(f(1.5, 1.5), N), N, [9]).
law((term_size(36028797018963967, N), term_size(36028797018963968, M)), N-M, [0-4]).
law((term_size(18446744073709551615, N), term_size(18446744073709551616, M)), N-M, [4-5]).
law((term_size(1r3, N), term_size(1r18446744073709551616, M)), N-M, [6-7]).
law((term_size("", K), term_size("1234567", N), term_size("123456é", M), term_size("123456€", L)),
    [K, N, M, L], [[3, 4, 4, 7]]).
% What a walk met in a term that contains itself says nothing to the next walk.
law(( B = f(f(f(f(f(f(f(l(B, _)))))))), ( term_size(B, 0) -> true ; catch(throw(B), C, true) ),
      C = f(f(f(f(f(f(f(l(D, V)))))))), ( D == C, var(V) -> X = same ; X = other ) ), X, [same]).

% Variables that occur once, in the order in which they are met. What is shared
% is there as often as it is met.
law((T = f(X, g(_, _), X), term_singletons(T, L)), T-L, [f(A, g(B, C), A)-[B, C]]).
law((G = g(X), term_singletons(f(G, Y, G, _), L), L = [A, _], A == Y), X, [_]).
law((G = g(_), H = h(G, _), term_singletons(f(H, H), L)), L, [[]]).
law((X = f(X), term_singletons(X, _)), x, raises(representation_error(acyclic_term))).

% The variables of a term as numbers.
law((T = f(X, g(_), X), numbervars(T, 5, N)), T-N, [f('$VAR'(5), g('$VAR'(6)), '$VAR'(5))-7]).
law((T = f(_), numbervars(T, -3, N)), T-N, [f('$VAR'(-3))- -2]).
law((X = f(X, _), numbervars(X, 0, N), X = f(_, Y)), N-Y, [1-'$VAR'(0)]).
law((X = f(X, A), numbervars(t(B,X), 5, N, [singletons(true)])), [B,A,N],
    [['$VAR'(5),'$VAR'(6),7]]).
law((numbervars(t(B,A,A), 5, N, [singletons(true)])), [B,A,N],
    [['$VAR'('_'),'$VAR'(5),6]]).
law((numbervars(t(B,A,A), 2, N, _{functor_name:v,singletons:true})), [B,A,N],
    [[v('_'),v(2),3]]).
law((numbervars(t(_,A,A), 0, N, [singletons=false,singletons])), N, [1]).
law(numbervars(t(_), 0, _, _{singletons:42}), x, raises(type_error(bool,42))).
law(numbervars(t(_), 0, _, [bad(a,b)]), x, raises(type_error(option,bad(a,b)))).
law(numbervars(t(_), 0, _, [singletons|1]), x, raises(type_error(list,1))).
law((T = f(X), \+ numbervars(T, 0, 7)), X, [_]).
law(numbervars(f(_), _, _), x, raises(instantiation_error)).
law(numbervars(f(_), a, _), x, raises(type_error(integer, a))).
law(numbervars(f(_), 1180591620717411303424, _), x,
    raises(representation_error(long(1180591620717411303424)))).
law((put_attr(X, attribute, 1), numbervars(X, 0, _)), x, raises(instantiation_error)).
law((put_attr(X, attribute, 1), catch(numbervars(f(X), 0, _), error(type_error(T, f(_)), _), true)), T,
    [free_of_attvar]).

% A term with variables has no hash, which is no error. A shared part and its
% copy have the same one.
law((term_hash(f(_), H), var(H)), x, [x]).
law((X = g(a), term_hash(f(X, X), H), term_hash(f(g(a), g(a)), I), H == I, integer(H)), x, [x]).

% If something waits for the end of a list, the list gets its elements one by
% one, and what wakes decides how long it is.
law((freeze(T, T = [a, b]), length([x|T], N)), N, [3]).
law((freeze(T, (T = [] ; T = [a])), length([x|T], N)), N, [1, 2]).
law((freeze(T, T = [a, b]), length([x|T], 3)), T, [[a, b]]).
law((freeze(T, T = [a, b]), length([x|T], 2)), x, []).
law((freeze(T, T = foo), length([x|T], _)), x, []).
law((freeze(T, T = [a|foo]), length([x|T], _)), x, []).
law((freeze(T, fail), length(T, _)), x, []).
law((freeze(T, throw(woken)), length(T, _)), x, throws(woken)).
law((freeze(T, true), once(length(T, N)), length(T, M)), N-M, [0-0]).
law((dif(T, []), dif(T, [_]), once(length(T, N))), N, [1]).
law((freeze(N, N > 2), once(length(T, N))), T, [[_, _, _]]).

% The first element that unifies, and no other.
leaves(Goal, Choice) :- call_cleanup(Goal, Done = true), ( Done == true -> Choice = no ; Choice = yes ).
law(memberchk(X-b, [1-a, 2-b, 3-b]), X, [2]).
law(memberchk(f(X, X), [f(1, 2), f(3, 3), f(4, 4)]), X, [3]).
law(memberchk(1, [1.0, 1]), x, [x]).
law(memberchk(c, [a, b]), x, []).
law((L = [a|_], memberchk(b, L)), L, [[a, b|_]]).
law((memberchk(a, L), memberchk(b, L), memberchk(a, L)), L, [[a, b|_]]).
law(memberchk(a, [a|b]), x, [x]).
law(memberchk(a, [c|b]), x, raises(type_error(list, b))).
law(memberchk(a, "abc"), x, raises(type_error(list, "abc"))).
law((L = [a, b|L], memberchk(b, L)), x, [x]).
law((X = f(X), memberchk(X, [f(f(a)), X])), x, [x]).
law((member(L, [[a, b, a], [b, a|_], _]), leaves(memberchk(a, L), C)), C, [no, no, no]).
law((numlist(1, 300000, L), memberchk(300000, L)), x, [x]).
law((length(L, 1000), memberchk(x, L), L = [H|T], term_variables(T, Vs), length(Vs, N)), H-N, [x-999]).
% Goals that an element wakes can refuse it.
law((dif(X, a), memberchk(X, [a, b, c])), X, [b]).
law((dif(X, a), memberchk(X, [a])), x, []).
law((freeze(X, X == c), memberchk(X-Y, [a-1, b-2, c-3, c-4])), Y, [3]).
law((freeze(X, throw(ball(X))), memberchk(X, [a, b])), x, throws(ball(a))).
law((freeze(T, T = [z|_]), memberchk(q, [a|T])), T, [[z, q|_]]).
law((freeze(T, T = [c]), memberchk(d, [a|T])), x, []).

% The same term: one that is kept once, or equal numbers, texts, and [].
law((term_to_atom(g(X, Y), 'g([], [])'), same_term(X, Y)), x, [x]).
law((copy_term([]-[], X-Y), same_term(X, Y)), x, [x]).
law((length(L, 0), same_term(L, [])), x, [x]).
law((atom_length(abc, N), same_term(N, 3)), x, [x]).
law((term_to_atom(f(X, Y), 'f([a], [a])'), same_term(X, Y)), x, []).
law((term_to_atom(f(X, Y), 'f("s", "s")'), same_term(X, Y)), x, [x]).
law((term_to_atom(f(X, Y), 'f(1.5, 1.5)'), same_term(X, Y)), x, [x]).

% What waits for variables, and attributes, belong to a term and its variants.
law((put_attr(X, a, 1), X =@= _), x, []).
law((put_attr(X, a, 1), _ =@= X), x, []).
law((put_attr(X, a, 1), put_attr(Y, a, 1), X =@= Y), x, [x]).
law((put_attr(X, a, 1), put_attr(Y, a, 2), X =@= Y), x, []).
law((put_attr(X, a, 1), put_attr(X, b, 2), put_attr(Y, b, 2), put_attr(Y, a, 1), X =@= Y), x, []).
law((put_attr(X, a, f(Y)), put_attr(Z, a, f(W)), g(X, Y) =@= g(Z, W)), x, [x]).
law((put_attr(X, a, f(_)), put_attr(Z, a, f(W)), g(X, _) =@= g(Z, W)), x, []).
law((put_attr(X, a, g(Y)), put_attr(Y, a, 1), put_attr(P, a, g(Q)), put_attr(Q, a, 2), X =@= P), x, []).
law((put_attr(X, a, 1), f(X, _) =@= f(X, _)), x, [x]).
law((put_attr(X, a, 1), g(X, _, _) =@= g(X, A, A)), x, []).
law((put_attr(X, a, 1), X \=@= _), x, [x]).
law((freeze(X, foo(_)), freeze(Y, foo(_)), X =@= Y), x, [x]).
law((freeze(X, foo), freeze(Y, bar), X =@= Y), x, []).
law((freeze(X, foo), freeze(X, bar), freeze(Y, bar), freeze(Y, foo), X =@= Y), x, []).
law((freeze(X, foo), freeze(Y, foo), f(X, X) =@= f(X, Y)), x, []).
law((freeze(X, foo(Y)), freeze(Y, foo(X)), f(X, Y) =@= f(Y, X)), x, [x]).
law((dif(X, 1), dif(Y, 1), X =@= Y), x, [x]).
law((dif(X, 1), dif(Y, 2), X =@= Y), x, []).
% Public SWI 10.1.21 values. The unbounded form hashes exact numbers
% by value. In the bounded form a variable below the requested prefix
% does not prevent an answer.
law((member(T,[aap,42,3.141592653589793,"hello world",hello(world),[a,b]]),term_hash(T,H)),
    H,[3331158974,1220239556,4260353184,1540712431,3978712206,3640712072]).
law((N is 366454713<<64, term_hash(N,H)), H, [2344943952]).
law((member(T,[9223372036854775807,18446744073709551616,-18446744073709551616,
               1r3,-1r3,0.0,-0.0,[a,[b,9223372036854775807]]]),term_hash(T,H)),
    H,[1342920194,871086286,848830023,1619139142,1861670483,754250009,3913372751,106094917]).
law((member(T,['東京','café',"café","你好",f(a()),f(a)]),term_hash(T,H)),
    H,[3642556777,2019463478,206606481,3846456332,2311696269,591282682]).
law((member(D,[-1,0,1,2,3]),term_hash([a,[b,9223372036854775807]],D,1000000007,H)),
    H,[45948237,440132426,147787251,328453577,89552901]).
law((term_hash(f(g(X)),1,1000000000,H),term_hash(f(g(X)),2,1000000000,K),
     term_hash(f(g(X)),3,1000000000,U),var(U),var(X)),H-K,[461411823-550670143]).
law((term_hash(18446744073709551616,-1,2147483647,H),term_hash(1r3,1,2147483647,K)),
    H-K,[1669332173-1747011238]).
law((X=f(X),Y=f(f(Y)),term_hash(X,H),term_hash(Y,H),term_hash(X,-1,1000000000,K)),
    H-K,[570532129-712556512]).
law(term_hash(_, _, 7, _), ok, raises(instantiation_error)).
law(term_hash(_, -2, 7, _), ok, raises(domain_error(not_less_than_zero,-2))).
law(term_hash(_, 1, 2147483648, _), ok, raises(representation_error(int(2147483648)))).
law((member(S,["-9223372036854775808r1","-18446744073709551616r2","-18446744073709551616r1"]),
     term_string(X,S),integer(X)), X, [-9223372036854775808,-9223372036854775808,-18446744073709551616]).

:- initialization(( check_laws(terms), halt )).
