% A goal that waits for a variable runs as soon as the variable has a value, before the goal that comes
% next. If it has several answers, the search comes back to that moment: what followed is done again,
% and what it computed is computed again, perhaps from other values.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

all(T, Goal, L) :- findall(T, Goal, L).

% A text can name a variable, attach a condition to it and mention its
% payload elsewhere. The returned term and the option lists share it.
read_tag(Text,Term,Options) :-
    setup_call_cleanup(set_prolog_flag(var_tag,attvar),
        read_term_from_atom(Text,Term,Options), set_prolog_flag(var_tag,dict)).
law(( read_tag('item(A,A{one:B},B)',item(X,Y,Z),[variable_names(Names),variables(Vars)]),
      X==Y, attvar(X), get_attr(X,one,V), Z==V, Names==['A'=X,'B'=Z], Vars==[X,Z],
      garbage_collect, copy_term(item(Y,Z),item(A,B)), get_attr(A,one,B), A\==Y ), x,[x]).
law(( read_tag('p(X{one:X},X{two:2})',p(V,V),[]), get_attrs(V,att(one,W,att(two,2,[]))),
      V==W ), x,[x]).
law(( read_tag('t(X{= : f(X)}, X)',t(A,B),[]), A==B, cyclic_term(A), A=f(A) ), x,[x]).
law(read_tag('p(X{= : Y},Y{= : 1})',T,[]), T,[p(1,1)]).
law(read_tag('X{a:1,a:2}',_,[]), x,raises(syntax_error(duplicate_attribute))).
law(read_tag('p(X{a:1},X{a:2})',_,[]), x,raises(syntax_error(duplicate_attribute))).
law(read_tag('p(X{= : 1},X{= : 2})',_,[]), x,raises(syntax_error(duplicate_label_value))).
law(read_tag('p(X{a:1},X{= : 2})',_,[]), x,raises(syntax_error(label_on_attvar))).
law(read_tag('p(X{= : 1},X{a:2})',_,[]), x,raises(syntax_error(attvar_on_label))).
law(( read_tag('X{}',X,[]), var(X), \+attvar(X), term_string(D,"Y{a:1}"), is_dict(D) ), x,[x]).
read_gate:attr_unify_hook(Expected,Value) :- Value=Expected.
law(read_tag('X{read_gate:yes}',no,[]), x,[]).
law(read_tag('X{read_gate:yes}',yes,[]), x,[x]).

% What is noted while a goal runs, up to its first answer.
note(X) :- nb_getval(notes, L), nb_setval(notes, [X|L]).
noted(Goal, Notes) :-
    nb_setval(notes, []), ( call(Goal) -> true ; note(no) ), nb_getval(notes, L), reverse(L, Notes).

% It runs at once, also where each step only copies a part of its input, and also if the call finds
% nothing in the end.
copied([], []).
copied([X|Xs], [X|Ys]) :- copied(Xs, Ys).
counted(z, z).
counted(s(N), s(M)) :- counted(N, M).
law(noted(( freeze(X, note(X)), copied([1, 2, 3], X) ), L), L, [[[1|_]]]).
law(noted(( freeze(X, note(X)), copied([1, 2|z], X) ), L), L, [[[1|_], no]]).
law(( freeze(X, ( X = [_|T], ( var(T) -> throw(early) ; throw(late) ) )), copied([1, 2, 3], X) ), X,
    throws(early)).
law(noted(( freeze(X, ( X = [_|T], freeze(T, note(T)) )), copied([1, 2, 3], X) ), L), L, [[[2|_]]]).
law(noted(( when(?=(X, [1, 3]), note(X)), copied([1, 2, 3], X) ), L), L, [[[1, 2|_]]]).
% A cyclic data term can settle a condition. A cycle through the
% inspected connectives cannot. A short-circuited branch stays untouched.
law((X=f(X),when(ground(X),true)),ok,[ok]).
law((X=(nonvar(a);X),when(X,true)),ok,[ok]).
law((X=(X,X),when(X,throw(unreachable))),no,raises(type_error(acyclic_term,_))).
law((X=(nonvar(_);X),when(X,throw(unreachable))),no,raises(type_error(acyclic_term,_))).
law((C=(nonvar(A),nonvar(B)),when((C;C),Done=yes),A=1,var(Done),B=2),Done,[yes]).
law(noted(( freeze(X, note(X)), counted(s(s(s(z))), X) ), L), L, [[s(_)]]).
law(( dif(X, [1, 2, 3]), copied([1, 2, 3], X) ), X, []).
law(( dif(X, [1, 2]), copied([1, 2, 3], X) ), X, [[1, 2, 3]]).

% The head wakes it, and the body computes something
one_of_two(X, X).
one_of_two(X, b(X)).
less(N, f(D)) :- M is N-1, one_of_two(M, D).
built(N, f(D)) :- M = g(N), one_of_two(M, D).
order(N, f(D)) :- compare(O, N, 2), one_of_two(O, D).
part(N, f(D)) :- arg(1, g(N, a), A), one_of_two(A, D).
name_of(N, f(D)) :- functor(g(N), F, A), one_of_two(F/A, D).
list_of(N, f(D)) :- g(N, a) =.. [F|As], one_of_two(F-As, D).
branch(N, f(D)) :- ( N > 1 -> M is N-1 ; M = 0 ), one_of_two(M, D).
steps(N, f(D)) :- M is N-1, K is M*2, one_of_two(M-K, D).
rule(N, X), N > 1 => X = f(D), M is N-1, one_of_two(M, D).
rule(_, X) => X = none.
law(( member(P, [less, built, order, part, name_of, list_of, branch, steps, rule]),
     all(D, ( freeze(X, member(_, [1, 2, 3])), call(P, 3, X), X = f(D) ), L) ), P-L,
    [less-[2, b(2), 2, b(2), 2, b(2)],
     built-[g(3), b(g(3)), g(3), b(g(3)), g(3), b(g(3))],
     order-[>, b(>), >, b(>), >, b(>)],
     part-[3, b(3), 3, b(3), 3, b(3)],
     name_of-[g/1, b(g/1), g/1, b(g/1), g/1, b(g/1)],
     list_of-[g-[3, a], b(g-[3, a]), g-[3, a], b(g-[3, a]), g-[3, a], b(g-[3, a])],
     branch-[2, b(2), 2, b(2), 2, b(2)],
     steps-[2-4, b(2-4), 2-4, b(2-4), 2-4, b(2-4)],
     rule-[2, b(2), 2, b(2), 2, b(2)]]).

% A goal of the body wakes it, between what is computed. The call of functor/3 makes variables.
after_result(N, X, D) :- X is N+1, M is N-1, one_of_two(M, D).
after_value(N, X, D) :- X = 1, M is N-1, K is M*M, L = [M, K], A =.. [h|L], one_of_two(A, D).
after_term(N, X, D) :- ( N > 1 -> functor(X, g, 2) ; true ), M is N-1, K = h(M), one_of_two(K, D).
after_branch(N, X, D) :- ( N > 1 -> functor(T, g, 2), X = T ; X = 1 ), M is N-1, one_of_two(M, D).
after_catch(N, X, D) :- catch(X = 1, _, true), M is N-1, one_of_two(M, D).
between_two(N, X, D) :- M is N-1, catch(X = M, _, true), K is M*2, one_of_two(K, D).
after_choice(N, X, D) :- ( X = 1 *-> M is N-1 ; M = 0 ), one_of_two(M, D).
after_test(N, X, D) :- \+ \+ X = 1, X = 2, M is N-1, one_of_two(M, D).
after_call(N, X, D) :- after_sum(N, X, K), M is K+1, one_of_two(M, D).
after_sum(N, X, K) :- K is N+1, X = K.
law(( member(P, [after_result, after_value, after_term, after_branch, after_catch, between_two,
     after_choice, after_test, after_call]),
     all(D, ( freeze(X, member(_, [1, 2])), call(P, 3, X, D) ), L) ), P-L,
    [after_result-[2, b(2), 2, b(2)], after_value-[h(2, 4), b(h(2, 4)), h(2, 4), b(h(2, 4))],
     after_term-[h(2), b(h(2)), h(2), b(h(2))], after_branch-[2, b(2), 2, b(2)],
     after_catch-[2, b(2), 2, b(2)], between_two-[4, b(4), 4, b(4)], after_choice-[2, b(2), 2, b(2)],
     after_test-[2, b(2), 2, b(2)], after_call-[5, b(5), 5, b(5)]]).
% What a condition or a cut decides is not left open.
in_condition(N, X, D) :- ( X = 1 -> M is N-1 ; M = 0 ), one_of_two(M, D).
before_cut(N, X, D) :- X = 1, !, M is N-1, one_of_two(M, D).
law(( member(P, [in_condition, before_cut]),
     all(D, ( freeze(X, member(_, [1, 2])), call(P, 3, X, D) ), L) ), P-L,
    [in_condition-[2, b(2)], before_cut-[2, b(2)]]).

% The other answer changes what the body computes from
sum(1, Y, D) :- M is Y+1, one_of_two(M, D).
two_sums(1, Y, D) :- M is Y+1, K is M*2, one_of_two(K, D).
sum_called(1, Y, D) :- sum(1, Y, D).
sum_caught(1, Y, D) :- catch(X is Y+1, _, true), one_of_two(X, D).
sum_tested(1, Y, D) :- catch(( X is Y+1, X > 2 ), _, true), one_of_two(X, D).
test_summed(1, Y, D) :- catch(( Y > 1, X is Y+1 ), _, true), one_of_two(X, D).
term_caught(1, Y, D) :- catch(X = g(Y), _, true), one_of_two(X, D).
law(( member(P, [sum, two_sums, sum_called, sum_caught, sum_tested, test_summed, term_caught]),
     all(D, ( freeze(A, member(Y, [1, 2, 3])), call(P, A, Y, D) ), L) ), P-L,
    [sum-[2, b(2), 3, b(3), 4, b(4)], two_sums-[4, b(4), 6, b(6), 8, b(8)],
     sum_called-[2, b(2), 3, b(3), 4, b(4)], sum_caught-[2, b(2), 3, b(3), 4, b(4)],
     sum_tested-[3, b(3), 4, b(4)], test_summed-[3, b(3), 4, b(4)],
     term_caught-[g(1), b(g(1)), g(2), b(g(2)), g(3), b(g(3))]]).
length_caught(1, Y, D) :- catch(atom_length(Y, X), _, true), one_of_two(X, D).
law(all(D, ( freeze(A, member(Y, [a, bb, ccc])), length_caught(A, Y, D) ), L), L,
    [[1, b(1), 2, b(2), 3, b(3)]]).
error_caught(1, Y, D) :- catch(X is Y+a, error(E, _), X = E), one_of_two(X, D).
law(all(D, ( freeze(A, member(Y, [1, 2])), error_caught(A, Y, D) ), L), L,
    [[type_error(evaluable, a/0), b(type_error(evaluable, a/0)),
      type_error(evaluable, a/0), b(type_error(evaluable, a/0))]]).

% At every level of a recursion, and with many answers
nested(0, a).
nested(N, f(D)) :- N > 0, M is N-1, nested(M, D).
law(all(X, ( freeze(X, member(_, [1, 2])), nested(3, X) ), L), L, [[f(f(f(a))), f(f(f(a)))]]).
law(all(X-K, ( freeze(X, member(K, [1, 2])), nested(1, X) ), L), L, [[f(a)-1, f(a)-2]]).
law(( all(x, ( freeze(X, between(1, 1000, _)), nested(20, X) ), L), length(L, N) ), N, [1000]).
twice_each(X) :- freeze(X, ( X = f(Y) -> ( true ; true ), twice_each(Y) ; true )).
law(( all(X, ( twice_each(X), nested(5, X) ), L), length(L, N), sort(L, S) ), N-S, [32-[f(f(f(f(f(a)))))]]).

% Facts, conditions and answers that are collected
fact(1). fact(2). fact(3).
pair(1, a). pair(2, b). pair(3, c).
law(( freeze(X, X > 1), all(X, fact(X), L) ), L, [[2, 3]]).
law(( freeze(X, X > 1), all(X-Y, pair(X, Y), L) ), L, [[2-b, 3-c]]).
law(( freeze(Y, Y == b), all(X, pair(X, Y), L) ), L, [[2]]).
law(( freeze(X, member(_, [1, 2])), all(X, fact(X), L) ), L, [[1, 1, 2, 2, 3, 3]]).
law(( dif(X, 2), all(X, fact(X), L) ), L, [[1, 3]]).
law(( dif(X, 2), bagof(X, fact(X), L) ), L, [[1, 3]]).
law(( dif(X, 2), forall(fact(X), X \== 2) ), x, [x]).
law(( freeze(X, X > 1), ( fact(X) -> true ; X = none ) ), X, [2]).
law(( freeze(X, X > 1), ( \+ fact(X) -> L = none ; L = some ) ), L, [some]).
law(( freeze(X, fail), ( fact(X) -> L = some ; L = none ) ), L, [none]).
law(( freeze(X, fail), ( \+ fact(X) -> L = none ; L = some ) ), L, [none]).
law(( freeze(X, X > 1), all(X, between(1, 3, X), L) ), L, [[2, 3]]).
law(( freeze(X, X > 1), all(X, ( member(Y, [1, 2, 3]), X is Y ), L) ), L, [[2, 3]]).
law(( freeze(X, X \== []), all(X-Y, append(X, Y, [1, 2]), L) ), L, [[[1]-[2], [1, 2]-[]]]).
law(( freeze(Y, Y \== [2]), all(X-Y, append(X, Y, [1, 2]), L) ), L, [[[]-[1, 2], [1, 2]-[]]]).

:- initialization(( check_laws(woken), halt )).
