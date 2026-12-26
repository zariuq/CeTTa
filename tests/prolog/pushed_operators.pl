:- use_module(laws).
:- use_module(library(operators)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Operators for a part of a file. */

/* What a name is now, sorted. */
now(Name, Types) :-
    findall(Priority-Type, current_op(Priority, Type, Name), Types0), msort(Types0, Types).
:- meta_predicate raised(0, -).
raised(Goal, Result) :-
    (   catch(Goal, error(Formal, _), true) -> ( nonvar(Formal) -> Result = Formal ; Result = yes )
    ;   Result = no
    ).

/* A file that declares some for itself. */
:- push_operators([op(700, xfx, =>>), op(200, xfy, **), op(300, fy, no)]).
rule(1, a =>> b).
rule(2, 2**3**4).
rule(3, no no a).
:- push_op(710, xfx, <=>).
rule(4, a =>> b <=> c =>> d).
:- pop_operators.
law(( member(N, [=>>, no, <=>]), now(N, L) ), L, [[], [], []]).
law(( rule(I, T), T =.. L ), I-L,
    [1-[=>>, a, b], 2-[**, 2, 3**4], 3-[no, no(a)], 4-[<=>, =>>(a, b), =>>(c, d)]]).
law(now(**, L), L, [[200-xfx]]).

/* What was before comes back, and the innermost goes first. */
law(( push_operators([op(700, xfx, ==>>), op(100, fy, ==>>)]), now(==>>, A),
     push_operators([op(200, xfy, ==>>)]), push_op(300, xf, zz), now(==>>, B), now(zz, C),
     pop_operators, now(==>>, D), now(zz, E), pop_operators, now(==>>, F) ), [A, B, C, D, E, F],
    [[[100-fy, 700-xfx], [100-fy, 200-xfy], [300-xf], [100-fy, 700-xfx], [], []]]).
law(( push_operators([op(300, fx, -), op(0, xfx, =)]), now(-, A), now(=, B), pop_operators, now(-, C),
     now(=, D) ), [A, B, C, D], [[[300-fx, 500-yfx], [], [200-fy, 500-yfx], [700-xfx]]]).
law(( push_op(300, xfx, yy), now(yy, A), ( pop_operators -> R = yes ; R = no ), now(yy, B) ), A-R-B,
    [[300-xfx]-no-[]]).
law(( pop_operators -> R = yes ; R = no ), R, [no]).

/* The same without the stack. */
law(( push_operators([op(300, xfx, -), op(400, yf, zz), op(700, xfx, m1:ww), op(700, xfx, m1:ww)], B),
     pop_operators(B), now(-, L), now(zz, Z), now(m1:ww, W) ), [B, L, Z, W],
    [[[op(500, yfx, user:(-)), op(0, yf, user:zz), op(0, xfx, m1:ww), op(0, xfx, m1:ww)],
     [200-fy, 500-yfx], [], []]]).
law(( push_operators([op(300, xfy, -)], B), now(-, L), pop_operators(B) ), B-L,
    [[op(500, yfx, user:(-))]-[200-fy, 300-xfy]]).
law(( push_operators(m2:[op(700, xfx, vv), op(700, xfx, m3:vv)], B), now(m2:vv, L), now(m3:vv, M),
     now(vv, U), pop_operators(B), now(m2:vv, L1) ), [B, L, M, U, L1],
    [[[op(0, xfx, m2:vv), op(0, xfx, m3:vv)], [700-xfx], [700-xfx], [], []]]).
law(( pop_operators([op(700, xfx, qq), op(200, xfx, qq)]), now(qq, A), pop_operators(op(0, xfx, qq)),
     now(qq, B) ), A-B, [[200-xfx]-[]]).

/* Errors come from op/3 and current_op/3. What was declared before stays. */
law(( member(O, [op(1300, xfx, a), op(a, xfx, a), op(700, foo, a), op(700, xfx, ','), op(700, xfx, 1),
     op(700, xfx, [a, b]), op(_, xfx, a), op(700, _, a), _, foo]), raised(push_operators([O]), R) ), R,
    [domain_error(operator_priority, 1300), type_error(integer, a),
     domain_error(operator_specifier, foo), permission_error(modify, operator, ','),
     type_error(atom, 1), type_error(atom, [a, b]), instantiation_error, instantiation_error,
     instantiation_error, no]).
law(( raised(push_operators([op(700, xfx, k1), op(1300, xfx, k2), op(700, xfx, k3)]), R), now(k1, A),
     now(k3, B), raised(pop_operators, S), op(0, xfx, k1) ), [R, A, B, S],
    [[domain_error(operator_priority, 1300), [700-xfx], [], no]]).
law(( member(O, [foo, [foo], [op(200, xfx, k4), foo], []]), raised(pop_operators(O), R) ), R,
    [no, no, no, yes]).
law(( push_operators([]), pop_operators, raised(pop_operators, R) ), R, [no]).
law(( member(G, [push_operators([op(700, xfx, k5)]), push_op(700, fy, k5), pop_operators,
     push_operators([op(700, xfx, k5)], _), pop_operators([op(0, xfx, k5)])]),
     call_cleanup(G, D = yes) ), D, [yes, yes, yes, yes, yes]).

:- initialization(( check_laws(pushed_operators), halt )).
