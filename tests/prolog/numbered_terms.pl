:- use_module(laws).
:- use_module(library(varnumbers)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Terms whose variables were numbered get variables again. */

law(( member(T, ['$VAR'(0), f('$VAR'(0), '$VAR'(1), '$VAR'(0)), [a, '$VAR'(1)|'$VAR'(1)],
     f(a, "s", 1.5), f(X, '$VAR'(0), X), _, [], g(h, '$VAR'(2))]), varnumbers(T, C) ), C,
    [_, f(A, _, A), [a, B|B], f(a, "s", 1.5), f(C, _, C), _, [], g(h, _)]).
/* Only integers from the start on count. */
law(( member(T-S, [f('$VAR'(3), '$VAR'(1), '$VAR'(3))-2, f('$VAR'(0), a, b)-1,
     f('$VAR'(-1), '$VAR'(0), a)-(-1), f('$VAR'(5), '$VAR'(4), a)-(2+3)]), varnumbers(T, S, C),
     C =.. [_|As], findall(K, ( member(A, As),
     ( var(A) -> K = variable ; A = '$VAR'(N) -> K = N ; K = A ) ), Ks), C = f(A1, _, A3),
     ( A1 == A3 -> R = same ; R = different ) ), Ks-R,
    [[variable, 1, variable]-same, [0, a, b]-different, [variable, variable, a]-different,
     [variable, 4, a]-different]).
law(( T = f('$VAR'(x), '$VAR'('X'), '$VAR'(1.0), '$VAR'(1, 2)), varnumbers(T, C),
     ( C == T -> R = unchanged ; R = C ) ), R, [unchanged]).
/* It undoes numbervars/3, and leaves variables as they are. */
law(( T = g(X, [Y, h(X)|Z], Y, Z), copy_term(T, T1), numbervars(T1, 0, N), varnumbers(T1, T2),
     ( T2 =@= T -> R = variant ; R = T2 ) ), N-R, [3-variant]).
law(( put_attr(A, some_module, 1), varnumbers(f(A, B, '$VAR'(0)), f(C, D, E)),
     ( C == A, D == B, var(E) -> R = same ; R = other ) ), R, [same]).

/* varnumbers_names(+Term, -Copy, -Bindings) */
law(varnumbers_names(f('$VAR'('X'), '$VAR'(1), '$VAR'(0), '$VAR'('X'), '$VAR'("s"), '$VAR'(g(1)), Y, Y),
    C, Bs), C-Bs, [f(A, B, C, A, D, E, F, F)-[0=C, 1=B, "s"=D, 'X'=A, g(1)=E]]).
law(( member(T, [a, _, f(_), '$VAR'(_)]), varnumbers_names(T, C, Bs) ), C-Bs,
    [a-[], _-[], f(_)-[], A-[_=A]]).

/* max_var_number(+Term, +Start, -Max) */
law(( member(T-S, [f('$VAR'(3), [a, '$VAR'(7)], '$VAR'(1))-0, f(a)-5, _-5, f('$VAR'(3))-5,
     f('$VAR'(x))-0, '$VAR'(-3)-(-5)]), max_var_number(T, S, M) ), M, [7, 5, 5, 5, 0, -3]).

law(( member(S, [foo, _]), catch(varnumbers(f(a), S, _), error(E, _), true) ), E,
    [type_error(evaluable, foo/0), instantiation_error]).
law(( C = f(C, '$VAR'(1)), member(G, [varnumbers(C, _), varnumbers_names(C, _, _)]),
     catch(G, error(E, _), true), functor(E, N, _) ), N, [domain_error, domain_error]).
nested(0, T, T) :- !.
nested(N, T0, T) :- N1 is N-1, nested(N1, s(T0), T).
law(( length(L, 50000), numbervars(L, 0, _), varnumbers(L, L1), term_variables(L1, Vs), length(Vs, N),
     nested(100000, p('$VAR'(1), '$VAR'(1)), D), varnumbers(D, D1), term_variables(D1, Ws),
     length(Ws, M) ), N-M, [50000-1]).
law(( member(G, [varnumbers(f('$VAR'(1)), _), varnumbers_names(f('$VAR'(1), '$VAR'(1)), _, _),
     max_var_number(f('$VAR'(1)), 0, _)]), call_cleanup(G, D = yes), D == yes ), x, [x, x, x]).

:- initialization(( check_laws(numbered_terms), halt )).
