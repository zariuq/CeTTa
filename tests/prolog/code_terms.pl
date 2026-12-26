:- use_module(laws).
:- use_module(library(prolog_code)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(solution_sequences)).
:- discontiguous law/3.

/* Goals, heads and bodies as terms. */

/* Conjunctions and disjunctions as lists. */
law(( member(T, [(a, b, c), ((a, b), c), ((a, b), (c, d)), a, 1, (a;b), m:(a, b), (true, a), [], f(x)]),
     comma_list(T, L) ), L,
    [[a, b, c], [a, b, c], [a, b, c, d], [a], [1], [(a;b)], [m:(a, b)], [true, a], [[]], [f(x)]]).
law(( member(L, [[a, b, c], [a], [(a, b), c], [a, (b, c)], [true]]), comma_list(T, L) ), T,
    [(a, b, c), a, ((a, b), c), (a, b, c), true]).
law(( member(T-L, [(a, b)-[a, b], (a, b)-[a|_], (a, b)-[_], (a, b)-[a, c], ((a, b), c)-[a, b, c],
     (a, _)-[a, b, c], _-[], _-foo, _-[a|foo]]), ( comma_list(T, L) -> R = T-L ; R = no ) ), R,
    [(a, b)-[a, b], (a, b)-[a, b], no, no, ((a, b), c)-[a, b, c], (a, b, c)-[a, b, c], no, no, no]).
law(( member(T, [(a;b;c), ((a;b);c), (a->b;c), (a, b), (a|b)]), semicolon_list(T, L) ), L,
    [[a, b, c], [a, b, c], [(a->b), c], [(a, b)], [(a| b)]]).
law(( member(L, [[a, b, c], [(a;b), c], [a]]), semicolon_list(T, L) ), T, [(a;b;c), ((a;b);c), a]).
law(( member(T-L, [_-_, (a, _)-_, (_, a)-_, _-[a|_], (a, _, b)-_]),
     findall(T-L, limit(3, comma_list(T, L)), Ls) ), Ls,
    [[A-[A], (B, C)-[B, C], (D, E, F)-[D, E, F]],
     [(a, G)-[a, G], (a, H, I)-[a, H, I], (a, J, K, L)-[a, J, K, L]], [(M, a)-[M, a],
     ((N, O), a)-[N, O, a], ((P, Q, R), a)-[P, Q, R, a]], [a-[a], (a, S)-[a, S], (a, T, U)-[a, T, U]],
     [(a, V, b)-[a, V, b], (a, (W, X), b)-[a, W, X, b], (a, (Y, Z, A1), b)-[a, Y, Z, A1, b]]]).
law(( member(G, [comma_list((a, b), _), comma_list(_, [a, b]), comma_list(_, [a]),
     comma_list((a, b), [a, b]), semicolon_list(_, [a, b])]), call_cleanup(G, D = yes), D == yes ), x,
    [x, x, x, x, x]).
to_the_left([], T, T).
to_the_left([X|Xs], T0, T) :- to_the_left(Xs, (T0, X), T).
law(( numlist(1, 50000, L), comma_list(T, L), comma_list(T, K), K == L, to_the_left(L, true, U),
     comma_list(U, M), length(M, N) ), N, [50001]).

/* Two bodies as one. */
law(( member(A-B, [a-b, true-b, a-true, true-true, (a, b)-c, a-(b, c), ((a, b), c)-d, _-true, true-_,
     _-a, (true, a)-b, (a, true)-b, false-a, (a;b)-c, (a, _)-b]), mkconj(A, B, C) ), C,
    [(a, b), b, a, true, (a, b, c), (a, b, c), ((a, b), c, d), _, _, (_, a), (true, a, b), (a, true, b),
     (false, a), ((a;b), c), (a, _, b)]).
law(( member(A-B, [a-b, false-b, a-false, fail-b, a-fail, false-false, fail-fail, (a;b)-c, a-(b;c),
     true-a, (a->b;c)-d, (false;a)-b, (a;false)-b, _-a, (a, b)-c]), mkdisj(A, B, C) ), C,
    [(a;b), b, a, b, a, false, fail, (a;b;c), (a;b;c), (true;a), (a->b;c;d), (false;a;b), (a;false;b),
     (_;a), (a, b;c)]).
law(( ( mkconj(a, b, (a, b)) -> R = yes ; R = no ), ( mkconj(a, b, c) -> S = yes ; S = no ) ), R-S,
    [yes-no]).

/* What the compiler knows, and what is an indicator. */
law(( member(G, [(a, b), (a;b), (a->b), (a*->b), \+a, (a|b), (_, _), !, true, call(a), findall(_, a, _),
     foo, _, 1, {a}, m:(a, b), once(a), [a]]), ( is_control_goal(G) -> R = yes ; R = no ) ), R,
    [yes, yes, yes, yes, yes, yes, yes, no, no, no, no, no, no, no, no, no, no, no]).
law(( member(P, [a/1, a//2, m:a/1, m:n:a/2, 'A b'/0, m:a//0, _:a/1, a, a/b, _/1, a/_, 1/1, a/(-1),
     [a/1], "a"/1, []/0, 1:a/1, m:_, a/1/2, f(x)/1]),
     ( is_predicate_indicator(P) -> R = yes ; R = no ) ), R,
    [yes, yes, yes, yes, yes, yes, no, no, no, no, no, no, no, no, no, no, no, no, no, no]).
law(is_predicate_indicator(_), x, raises(instantiation_error)).

/* Indicators and heads. */
law(( member(P, [a/1, a/0, a//2, m:a/1, _:a/1, m:n:a/2, a//(-1), 1:a/1]), pi_head(P, H) ), H,
    [a(_), a, a(_, _, _, _), m:a(_), _:a(_), m:n:a(_, _), a(_), 1:a(_)]).
law(( member(H, [a, a(1), m:a(1), _:a(1), m:n:a(1), (a, b), [a], (a-->b), m:(a:-b)]),
     pi_head(P, H) ), P, [a/0, a/1, m:a/1, _:a/1, m:n:a/1, (',')/2, '[|]'/2, (-->)/2, m:(:-)/2]).
law(( member(P-H, [a/1-a(1), a/1-a(1, 2), (_:a/1)-(m:a(_)), (_/_)-a(1), (_//_)-a(1, 2), (_:_)-(m:a(1)),
     (a//_)-a(1, 2), b/_-a(1)]), ( pi_head(P, H) -> R = P-H ; R = no ) ), R,
    [a/1-a(1), no, (m:a/1)-(m:a(_)), a/1-a(1), a//0-a(1, 2), (m:a/1)-(m:a(1)), a//0-a(1, 2), no]).
law(( member(P-H, [_-_, a-_, (a/b)-_, _/1-_, a/_-_, 1/1-_, [a/1]-_, (m:_)-_, _-1, _-"s", _-[], _-(m:_),
     _-(m:1), (m:a/1)-a(1), (a/(-1))-_, (a//_)-_]), catch(pi_head(P, H), error(E, _), true) ), E,
    [instantiation_error, type_error(predicate_indicator, a), type_error(integer, b),
     instantiation_error, instantiation_error, type_error(atom, 1),
     type_error(predicate_indicator, [a/1]), instantiation_error, type_error(callable, 1),
     type_error(callable, "s"), type_error(callable, []), instantiation_error, type_error(callable, 1),
     type_error(predicate_indicator, m:a/1), domain_error(not_less_than_zero, -1),
     instantiation_error]).
law(( member(H, [a, a(1), m:a(1), (a, b), [a]]), head_name_arity(H, N, A) ), N/A,
    [a/0, a/1, (:)/2, (',')/2, '[|]'/2]).
law(( member(N/A, [a/0, a/2, []/0, (:)/2]), head_name_arity(H, N, A) ), H, [a, a(_, _), [], _:_]).
law(( member(T, [t(_, _, _), t(1, _, _), t([], _, _), t(_, 1, 0), t(_, "s", 0), t(_, _, 1), t(_, a, _),
     t(_, a, -1), t(_, a, foo), t(_, f(x), 0)]), T = t(H, N, A),
     catch(head_name_arity(H, N, A), error(E, _), true) ), E,
    [instantiation_error, type_error(callable, 1), type_error(callable, []), type_error(atom, 1),
     type_error(atom, "s"), instantiation_error, instantiation_error,
     domain_error(not_less_than_zero, -1), type_error(integer, foo), type_error(atom, f(x))]).
law(( member(G, [a, a(1), a(1, _, f(_)), m:a(1), _, m:_, _:a(1), m:n:a(1), [a], (a, b)]),
     most_general_goal(G, H) ), H,
    [a, a(_), a(_, _, _), m:a(_), _, m:_, _:a(_), m:n:a(_), [_|_], (_, _)]).
law(( member(G, [1, "s", [], m:1]), catch(most_general_goal(G, _), error(E, _), true) ), E,
    [type_error(compound, 1), type_error(compound, "s"), type_error(compound, []),
     type_error(compound, 1)]).

/* Goals with more arguments. */
law(( member(G-E, [a-[1, 2], a(x)-[1], a(x)-[], _-[1], _-[], call(a)-[1], (a, b)-[1], [x]>>p(x)-[1]]),
     extend_goal(G, E, L) ), L,
    [a(1, 2), a(x, 1), a(x), call(_, 1), call(_), call(a, 1), ','(a, b, 1), >>([x], p(x), 1)]).
law(( member(G-E, [(m:a(x))-[1], (m:n:a)-[1], (m:_)-[1], (_:a)-[1]]), once(extend_goal(G, E, L)) ), L,
    [m:a(x, 1), m:n:a(1), m:call(_, 1), _:a(1)]).
law(( member(G-E, [1-[1], "s"-[1], a-_, a-[1|_], a-foo]),
     catch(extend_goal(G, E, _), error(F, _), true) ), F,
    [type_error(compound, 1), type_error(compound, "s"), instantiation_error, instantiation_error,
     type_error(list, [a|foo])]).

/* Names for messages. */
law(( member(P, [append/3, lists:append/3, user:foo/2, system:atom_length/2, m:foo//1, 'A b'/2, (+)/2,
     m:(:)/2, (dynamic)/1]), predicate_label(P, L), predicate_sort_key(P, K) ), L-K,
    ['append/3'-append, 'lists:append/3'-append, 'foo/2'-foo, 'atom_length/2'-atom_length,
     'm:foo//1'-foo, 'A b/2'-'A b', '+/2'-(+), 'm::/2'-(:), 'dynamic/1'-(dynamic)]).
law(( member(P, [_, a, _/1, 1/2, a/b, m:_, _:a/1, f(x)]),
     catch(predicate_label(P, _), error(E, _), true) ), E,
    [instantiation_error, type_error(predicate_indicator, a), instantiation_error, type_error(atom, 1),
     type_error(integer, b), instantiation_error, instantiation_error,
     type_error(predicate_indicator, f(x))]).
law(( member(P, [a, f(x), m:1]), ( predicate_sort_key(P, _) -> R = yes ; R = no ) ), R, [no, no, no]).
:- multifile user:prolog_predicate_name/2.
user:prolog_predicate_name(M:labelled(_), 'the labelled one') :- M == code_terms_m.
law(( member(P, [code_terms_m:labelled/1, code_terms_m:labelled/2, labelled/1]),
     predicate_label(P, L) ), L, ['the labelled one', 'code_terms_m:labelled/2', 'labelled/1']).

/* What a body calls: itself, its parts, and the goals among the arguments of what it calls. */
:- meta_predicate code_terms_m:here(0), several(0, +, 1, //), qualified(^), any(:, 0).
code_terms_m:here(_).
several(_, _, _, _).
qualified(_).
any(_, _).
calls(G, Cs) :- findall(C, body_term_calls(G, C), Cs).
law(( member(G, [a(1), (a, b), (a;b), (a->b;c), (a*->b;c), \+a, !, call(a), forall(a, b),
     findall(x, a, _), catch(a, _, b), once((a, b)), ((a, b), c), (a, findall(y, (b, c), _)), {a},
     (a:-b), [a], 1, _, (_, a), \+_]), calls(G, Cs) ), Cs,
    [[a(1)], [(a, b), a, b], [(a;b), a, b], [(a->b;c), (a->b), a, b, c], [(a*->b;c), (a*->b), a, b, c],
     [\+a, a], [!], [call(a), a], [forall(a, b), a, b], [findall(x, a, _), a], [catch(a, _, b), a, b],
     [once((a, b)), (a, b), a, b], [((a, b), c), (a, b), a, b, c], [(a, findall(y, (b, c), _)), a,
     findall(y, (b, c), _), (b, c), b, c], [{a}], [(a:-b)], [[a]], [1], [_], [(_, a), _, a], [\+_, _]]).
law(( member(G, [call(a, 1), maplist(p, [a], _), maplist(p(1), [a]), maplist(_, [a]),
     foldl(p, [1], 0, _), call(call(a), 1), call(_, 1), call(_), several(a, b, c, d), qualified(X^p(X)),
     any(a, b), setof(X, Y^p(X, Y), _)]), calls(G, Cs) ), Cs,
    [[call(a, 1), a(_)], [maplist(p, [a], _), p(_, _)], [maplist(p(1), [a]), p(1, _)],
     [maplist(_, [a]), call(_, _)], [foldl(p, [1], 0, _), p(_, _, _)],
     [call(call(a), 1), call(a, _), a(_)], [call(_, 1)], [call(_)],
     [several(a, b, c, d), a, c(_), d(_, _)], [qualified(A^p(A))], [any(a, b), b],
     [setof(B, C^p(B, C), _)]]).
law(( member(G, [m:(a, b), (a, m:b), call(m:a), call(m:(a, b)), call(user:(a, b)), m:call(m:a),
     (a, m:n:b), m:_, call(m:_), _:a, call(_:a), code_terms_m:here(a), here(a),
     call(code_terms_m:here(b)), code_terms_m:call(here(a))]), calls(G, Cs) ), Cs,
    [[(a, b), a, b], [(a, m:b), a, m:b], [call(m:a), m:a], [call(m:(a, b)), m:(a, b), m:a, m:b],
     [call(user:(a, b)), (a, b), a, b], [call(m:a), a], [(a, m:n:b), a, n:b], [_], [call(m:_)], [a],
     [call(_:a), _:a], [here(a), a], [here(a)], [call(code_terms_m:here(b)), code_terms_m:here(b),
     code_terms_m:b], [call(here(a)), here(a), a]]).
law(( member(G, [maplist(1, [2]), maplist("s", [1])]), catch(calls(G, _), error(E, _), true) ), E,
    [type_error(compound, 1), type_error(compound, "s")]).
law(( body_term_calls((a(1), b, findall(_, a(2), _)), a(X)) ), X, [1, 2]).
law(( member(G, [body_term_calls(a, _), body_term_calls((a, b), b)]), call_cleanup(G, D = yes),
     D == yes ), x, []).
law(( numlist(1, 1000, L), comma_list(B, L), findall(C, body_term_calls(B, C), Cs), length(Cs, N) ), N,
    [1999]).

:- initialization(( check_laws(code_terms), halt )).
