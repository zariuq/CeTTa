/* Is a function of the engine asked for a result that is known before it runs?
 *
 * (let PATTERN (f ..) BODY) unifies PATTERN with the result of f before f runs. That is a filter as long as f computes its
 * result and compares it. A function that lets a known result steer it answers what it would never answer when asked freely:
 *   (collapse (let () (car-atom (a b)) yes))         is (yes), though (car-atom (a b)) is a
 *   (collapse (let ab (str:concat "a" "b") yes))     is (yes), though (str:concat "a" "b") is "ab"
 * So for code that decides something the rule is:
 *   The result of a function of the engine or of its library goes into a new variable and is compared afterwards, by == or by
 *   case. This also holds where a function written in MeTTa hands such a result on as its own, or as a part of its own.
 * Free of the rule are the functions of compares_its_result/2 below, which (wrong_answers) tests, and no_computation/1.
 *
 *   (known_results PREFIXES)   (Looked CLAUSES CALLS FOUND) for all clauses of the functions whose names begin with one of PREFIXES:
 *                              how many clauses, how many calls of functions that the rule is about, and the list of
 *                              (Known CALLER FUNCTION RESULT), which is empty if the rule holds. CALLER is where RESULT became
 *                              known; FUNCTION is what it reaches, there or in a function that CALLER asks. The list also has
 *                              (Hidden CALLER FORM) for a form whose inner calls are not looked at: a lambda, map-atom, foldl-atom,
 *                              filter-atom, foldall and forall.
 *   (wrong_answers)            (Tried CALLS FOUND) for the functions that are free of the rule, FOUND a list of
 *                              (Wrong FUNCTION ARGUMENTS RESULT)
 */

:- use_module(library(lists)).
:- use_module(library(aggregate)).
:- use_module(library(occurs)).

/* Free of the rule, each with arguments for the test. */
compares_its_result(==, [[a, a], [a, b], [1, 1], ["a", a], [[], []]]).
compares_its_result(<, [[1, 2], [2, 1], [1, 1]]).
compares_its_result(<=, [[1, 2], [2, 1], [1, 1]]).
compares_its_result(>, [[1, 2], [2, 1], [1, 1]]).
compares_its_result(>=, [[1, 2], [2, 1], [1, 1]]).
compares_its_result(+, [[1, 2], [18446744073709551616, 1]]).
compares_its_result(-, [[3, 2], [2, 3]]).
compares_its_result(*, [[3, 2], [4294967296, 4294967296]]).
compares_its_result(/, [[6, 2], [7, 2]]).
compares_its_result('%', [[7, 2], [6, 2]]).
compares_its_result('index-atom', [[[a, "b", 3, []], 0], [[a, "b", 3, []], 1], [[a, "b", 3, []], 2], [[a, "b", 3, []], 3]]).
compares_its_result('size-atom', [[[]], [[a]], [[a, b]]]).
compares_its_result(superpose, [[[a, b]], [[]], [[1, "1"]]]).
compares_its_result(cons, [[a, []], [a, [b]]]).
compares_its_result('integer:and', [[5, 3], [5, 2]]).
compares_its_result('integer:or', [[5, 3]]).
compares_its_result('integer:xor', [[5, 5], [5, 3], [1.0, 1.0]]).
compares_its_result('str:is-all-in', [[digit, "12"], [digit, "1a"], [digit, ""], [digit, 12], [nothing, "1"]]).
compares_its_result('json:parse', [["1"], ["\"a\""], ["true"], ["null"], ["\"1\""], ["[]"], ["{}"], ["x"]]).
/* These have an effect or read a cell or a space; what they give back is no computation. */
no_computation(F) :- memberchk(F, ['get-state', 'change-state!', 'add-atom', 'remove-atom', match, empty, 'println!', 'new-space']).

wrong_answers(['Tried', Tried, Found]) :-
    findall([F, Args], ( compares_its_result(F, Calls), fun(F), member(Args, Calls) ), All),
    length(All, Tried),
    findall(['Wrong', F, Args, K],
            ( member([F, Args], All), answers(F, Args, _, Rs), another_result(K), \+ ( member(R, Rs), R == K ), answers(F, Args, K, [_|_]) ),
            Found).

another_result(K) :- member(K, [[], a, "a", b, "b", 0, 1, 2, 3, "1", '1', 1.0, 0.0, true, false, "true", 'JsonNull', [a], [a, b], ['Error'], 18446744073709551616]).
answers(F, Args, K, Rs) :- append(Args, [K], As), G =.. [F|As], catch(findall(K, G, Rs), _, Rs = []).

/* Every function is gone through with a new variable for its result, and again with each pattern for which another one asks it. */
known_results(Prefixes, ['Looked', Looked, Calls, Found]) :-
    findall(asked(F/A, _, F), ( mine(Prefixes, F, A, H), once(clause(H, _)) ), Start),
    findall(B, ( mine(Prefixes, _, _, H), clause(H, B) ), Bodies),
    length(Bodies, Looked),
    aggregate_all(count, ( member(B, Bodies), goal_in(B, G), functor(G, F, A), about(F, A) ), Calls),
    findall(['Hidden', F, Form], ( mine(Prefixes, F, _, H), clause(H, B), hidden(B, Form) ), Hidden),
    follow(Start, [], Hidden, Found0), sort(Found0, Found).

mine(Prefixes, F, A, H) :- in_metta(F, A, H), once(( member(P, Prefixes), atom_concat(P, _, F) )).
in_metta(F, A, H) :- fun(F), arity(F, A), functor(H, F, A), predicate_property(H, dynamic).

/* The rule is about functions that are not written in MeTTa, and about a call through a variable, which may reach any. */
about(F, A) :- fun(F), arity(F, A), functor(H, F, A), \+ predicate_property(H, dynamic), \+ compares_its_result(F, _), \+ no_computation(F).
about(reduce, 2).

hidden(B, Form) :-
    sub_term(X, B),
    ( compound(X), functor(X, Form, _), memberchk(Form, [>>, foldall, forall])
    ; atom(X), atom_concat(lambda_, _, X), Form = lambda
    ; compound(X), functor(X, F, _), atom_concat(lambda_, _, F), Form = lambda ).

follow([], _, Found, Found).
follow([Q|Qs], Seen, Found0, Found) :- member(S, Seen), S =@= Q, !, follow(Qs, Seen, Found0, Found).
follow([Q|Qs], Seen, Found0, Found) :-
    Q = asked(F/A, _, _),
    functor(H, F, A),
    findall(X, ( clause(H, B), copy_term(Q, asked(_, R, By)), asks(H, B, R, By, X) ), Xs),
    findall(K, member(known(K), Xs), Ks), append(Ks, Found0, Found1),
    findall(N, member(next(N), Xs), Ns), append(Ns, Qs, Rest),
    follow(Rest, [Q|Seen], Found1, Found).

/* One clause, with its result R known as far as the caller knows it: every function that is asked for something known. */
asks(H, B, R, By, X) :-
    H =.. [F|As], append(Inputs, [Out], As),
    mark(Inputs), unify_known(Out, R),
    visit(B, P, K), K \== '$on',
    ( By == F -> Caller = F ; Caller = By ),
    functor(P, N, A),
    ( about(N, A) -> shown(K, S), X = known(['Known', Caller, N, S])
    ; N == once -> shown(K, S), X = known(['Known', Caller, N, S])
    ; in_metta(N, A, _), cut(4, K, K1), X = next(asked(N/A, K1, Caller)) ).

/* visit(Goals, P, K) answers P, a goal that is asked for the known result K, for every such goal, and at last K = '$on' with all
 * variables of the goals known. The goals are gone through in their order and unifications are done as they stand. */
visit(G, _, _) :- var(G), !, fail.
visit((A, B), P, K) :- !, visit(A, P0, K0), ( K0 == '$on' -> visit(B, P, K) ; P = P0, K = K0 ).
visit(X = Y, _, '$on') :- !, unify_known(X, Y).
visit(G, P, K) :- control(G, Gs), !,
    ( G = once(G1), last_result(G1, R), nonvar(R), P = G, K = R
    ; member(A, Gs), visit(A, P, K), K \== '$on'
    ; mark(G), K = '$on' ).
visit(G, P, K) :-
    G =.. [_|As],
    ( As \== [], last(As, R), nonvar(R), P = G, K = R
    ; mark(G), K = '$on' ).

control((A -> B ; C), [(A, B), C]) :- !.
control((A *-> B ; C), [(A, B), C]) :- !.
control((A ; B), [A, B]).
control((A -> B), [(A, B)]).
control((A *-> B), [(A, B)]).
control(findall(_, G, _), [G]).
control(catch(G, _, H), [G, H]).
control(\+ G, [G]).
control(once(G), [G]).

goal_in(G, _) :- var(G), !, fail.
goal_in((A, B), X) :- !, ( goal_in(A, X) ; goal_in(B, X) ).
goal_in(G, X) :- control(G, Gs), !, member(A, Gs), goal_in(A, X).
goal_in(G, G).

last_result((_, B), R) :- !, last_result(B, R).
last_result(G, R) :- G =.. [_|As], As \== [], last(As, R).

/* '$known' stands for any value that is there already. It goes with everything, and the parts of the other side are then known. */
mark(T) :- term_variables(T, Vs), maplist(=('$known'), Vs).
unify_known(X, Y) :- ( var(X) ; var(Y) ), !, X = Y.
unify_known(X, Y) :- X == '$known', !, mark(Y).
unify_known(X, Y) :- Y == '$known', !, mark(X).
unify_known(X, Y) :- compound(X), compound(Y), !, X =.. [F|As], Y =.. [F|Bs], same_length(As, Bs), maplist(unify_known, As, Bs).
unify_known(X, X).

cut(_, K, K) :- var(K), !.
cut(0, K, '$known') :- compound(K), !.
cut(N, K, C) :- compound(K), !, M is N - 1, K =.. [F|As], maplist(cut(M), As, Bs), C =.. [F|Bs].
cut(_, K, K).

shown(K, S) :- ( K == '$known' -> S = value ; S = K ).
