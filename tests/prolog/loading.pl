% Loading files: what an error leaves behind, conditional parts, expansion of
% what is read, the order of directives, modules, and loading a second time.
% The messages about the errors go to user_error and are not compared.
:- use_module(laws).
:- use_module(library(filesex)).
:- discontiguous law/3.
:- dynamic place/1, noted/1.
:- tmp_file(loading, D), make_directory(D), assertz(place(D)).
:- multifile shared/1.
:- dynamic shared/1.

path(Name, Path) :- place(D), directory_file_path(D, Name, Path).
file(Name, Lines) :-
    path(Name, P),
    setup_call_cleanup(open(P, write, S, [encoding(utf8)]), forall(member(L, Lines), format(S, "~w~n", [L])), close(S)).
load(Name) :- load(Name, []).
load(Name, Options) :- path(Name, P), load_files(user:P, [silent(true)|Options]).
note(X) :- assertz(noted(X)).
notes(L) :- findall(X, retract(noted(X)), L).
with(Lines, L) :- notes(_), file('text.pl', Lines), load('text.pl'), notes(L).
clauses(Lines, Head, L) :- file('text.pl', Lines), load('text.pl'), findall(Head, catch(user:Head, _, fail), L).

law(clauses(["e1(a).", "e1(b", "e1(c).", "e1(d)."], e1(_), L), L, [[e1(a), e1(d)]]).
law(clauses(["e2(a).", "3.", "e2(b)."], e2(_), L), L, [[e2(a), e2(b)]]).
law(clauses(["e3(a).", "e3(b) :- 1.", "e3(c)."], e3(_), L), L, [[e3(a), e3(c)]]).
law(clauses(["e4(a).", "atom_length(_, 3).", "e4(b)."], e4(_), L), L, [[e4(a), e4(b)]]).
law(clauses(["e5(a).", ":- fail.", ":- atom_length(_, _).", ":- throw(ball).", "e5(b)."], e5(_), L), L,
    throws(ball)).
law(clauses(["e6(a).", ":- include(no_such_file).", ":- use_module(no_such_file).", "e6(b)."], e6(_), L), L,
    raises(existence_error(source_sink, no_such_file))).
law(clauses(["e7(a).", ":- nosuch_directive_at_all(1).", "e7(b)."], e7(_), L), L, [[e7(a), e7(b)]]).
law(clauses(["e8(a).", "'quoted", "e8(b).'.", "e8(c)."], e8(_), L), L, [[e8(a), e8(c)]]).
law(clauses(["e9(a).", "e9(b)"], e9(_), L), L, [[e9(a)]]).
law(clauses(["e10(a). e10(b). /* no end", "e10(c)."], e10(_), L), L, [[e10(a), e10(b)]]).
law((file(inc, ["i1(b).", "i1(", "i1(c)."]), clauses(["i1(a).", ":- include(inc).", "i1(d)."], i1(_), L)),
     L,
    [[i1(a), i1(b), i1(d)]]).
law((path(no_such_file, P), catch(load_files(P, []), error(E, _), true), E =.. [N, K|_]), N/K,
    [existence_error/source_sink]).

law(with([":- note(1).", ":- initialization(note(3)).", ":- note(2)."], L), L, [[1, 2, 3]]).
law(with([":- initialization(note(b)).", ":- initialization(note(c)).", ":- note(a)."], L), L, [[a, b, c]]).
law(with([":- initialization(note(now), now).", ":- note(a)."], L), L, [[now, a]]).
law((file(i2, [":- initialization(note(inner)).", ":- note(i)."]),
     with([":- initialization(note(outer)).", ":- note(o).", ":- place(D), directory_file_path(D, i2, P), load_files(P, [silent(true)]).", ":- note(p)."], L)),
     L,
    [[o, i, inner, p, outer]]).

law(with([":- if(true).", ":- note(1).", ":- else.", ":- note(2).", ":- endif."], L), L, [[1]]).
law(with([":- if(fail).", ":- note(1).", ":- elif(true).", ":- note(2).", ":- elif(true).", ":- note(3).", ":- else.", ":- note(4).", ":- endif."],
     L), L,
    [[2]]).
law(with([":- if(fail).", ":- if(true).", ":- note(1).", ":- endif.", ":- else.", ":- note(2).", ":- endif."],
     L), L,
    [[2]]).
law(with([":- if(fail).", "this is ( no term.", ":- endif.", ":- note(1)."], L), L, [[1]]).
law(with([":- if(nosuch_condition).", ":- note(1).", ":- endif.", ":- note(2)."], L), L, [[2]]).
law(with([":- if((X = 1, X == 1)).", ":- note(1).", ":- endif."], L), L, [[1]]).
law(with([":- else.", ":- note(1)."], L), L, [[1]]).
law(with([":- if(true).", ":- note(1)."], L), L, [[1]]).

law(clauses(["term_expansion(x1(X), x2(X)).", "x1(a).", "x1(b)."], x2(_), L), L, [[x2(a), x2(b)]]).
law(clauses(["term_expansion(y1(X), [y2(X), y2(z)]).", "y1(a)."], y2(_), L), L, [[y2(a), y2(z)]]).
law(clauses(["term_expansion(z1(_), []).", "z2(1).", "z1(a).", "z2(2)."], z2(_), L), L, [[z2(1), z2(2)]]).
law(with(["term_expansion(go(X), (:- note(X))).", "go(1).", "go(2)."], L), L, [[1, 2]]).
law((file('end.pl', ["term_expansion(end_of_file, _) :- note(end), fail.", ":- note(a)."]), notes(_),
     load('end.pl'), notes(L), file('end.pl', ["none."]), load('end.pl')), L,
    [[a, end]]).
law((clauses(["goal_expansion(old_goal(X), X = 1).", "g1(X) :- old_goal(X)."], g1(_), L)), L, [[g1(1)]]).
law((clauses(["goal_expansion(o2(X), o3(X)).", "goal_expansion(o3(X), X = 2).", "g2(X) :- ( true, \\+ \\+ o2(X) -> o2(X) ; fail )."], g2(_), L)),
     L,
    [[g2(2)]]).
law((clauses(["goal_expansion(o4(X), X = 3).", "g3(L) :- findall(X, o4(X), L)."], g3(_), L)), L,
     [[g3([3])]]).
law((clauses(["term_expansion((h(X) --> B), (h2(X) --> B)).", "h(1) --> \"a\"."], (phrase(h2(_), `a`)), L)),
     L,
    [[phrase(h2(1), [97])]]).
law((clauses(["term_expansion(t1(X), t2(X)) :- X > 0.", "t1(1).", "t1(a).", "t1(2)."], t2(_), L)), L,
    [[t2(1), t2(2)]]).
law(with([":- dynamic user:goal_expansion/2.", ":- retractall(user:goal_expansion(_, _)), retractall(user:term_expansion(_, _)).", ":- note(clean)."],
     L), L,
    [[clean]]).

law((file('m1.pl', [":- module(m1, [a/1, op(700, xfx, ==>>)]).", "a(X) :- b(X).", "b(1)."]), load('m1.pl'),
     a(X)), X,
    [1]).
law((catch(b(_), error(E, _), true)), E, [existence_error(procedure, b/1)]).
law((m1:b(X)), X, [1]).
law(clauses(["o(x ==>> y)."], o(_), L), L, [[o(x==>>y)]]).
law((file('m2.pl', [":- module(m2, [missing/1, there/1]).", "there(1)."]), load('m2.pl'), there(X)), X,
     [1]).
law((file('m3.pl', [":- module(m3, [p3/1, q3/1]).", "p3(1). q3(2)."]), path('m3.pl', P),
     use_module(P, [p3/1 as r3]), r3(X), \+ catch(q3(_), _, fail)), X,
    [1]).
law((path('m3.pl', P), use_module(P, except([p3/1])), q3(X)), X, [2]).
law((file('m4.pl', [":- module(m4, []).", ":- reexport(m3)."]), load('m4.pl'),
     module_property(m4, exports(L0)), msort(L0, L)), L,
    [[p3/1, q3/1]]).
law((file('m5.pl', [":- module(m5, [v/1]).", "term_expansion(w(X), v(X)).", "w(1)."]), load('m5.pl'), v(X)),
     X,
    [1]).
law((clauses(["w(1)."], w(_), L)), L, [[w(1)]]).
law((file('m6.pl', [":- module(m6, [s6/1]).", ":- dynamic s6/1.", "s6(1).", ":- assertz(s6(2)).", ":- assertz(m6b:s6(3))."]),
     load('m6.pl'), findall(X, s6(X), L)), L,
    [[1, 2]]).
law((file('plain.pl', ["pl(1)."]), path('plain.pl', P),
     catch(load_files(P, [must_be_module(true)]), error(E, _), true), E =.. [N|_]), N,
    [domain_error]).
law((file('plain2.pl', ["pl2(1)."]), path('plain2.pl', P), load_files(other:P, []), other:pl2(X),
     \+ catch(pl2(_), _, fail)), X,
    [1]).

law((file('r1.pl', ["again(1).", "again(2)."]), load('r1.pl'), file('r1.pl', ["again(3)."]), load('r1.pl'),
     findall(X, again(X), L)), L,
    [[3]]).
law((file('r2.pl', [":- note(loaded).", "r2(1)."]), notes(_), path('r2.pl', P), ensure_loaded(P),
     ensure_loaded(P), notes(L)), L,
    [[loaded]]).
law((notes(_), path('r2.pl', P), load_files(P, [if(not_loaded)]), load_files(P, [if(true)]), notes(L)), L,
    [[loaded]]).
law((file('s1.pl', ["same(1)."]), file('s2.pl', ["same(2)."]), load('s1.pl'), load('s2.pl'),
     findall(X, same(X), L)), L,
    [[2]]).
law((file('u1.pl', [":- multifile shared/1.", "shared(1)."]),
     file('u2.pl', [":- multifile shared/1.", "shared(2)."]), load('u1.pl'), load('u2.pl'),
     findall(X, shared(X), L0), msort(L0, L)), L,
    [[1, 2]]).
law((file('u1.pl', [":- multifile shared/1.", "shared(3)."]), load('u1.pl'), findall(X, shared(X), L0),
     msort(L0, L)), L,
    [[2, 3]]).
law((file('d1.pl', [":- dynamic state/1.", "state(1)."]), load('d1.pl'), assertz(state(2)),
     findall(X, state(X), L)), L,
    [[1, 2]]).
law((clauses(["sp(1).", "other_sp(1).", "sp(2)."], sp(_), L)), L, [[sp(1), sp(2)]]).
law((clauses([":- discontiguous sq/1.", "sq(1).", "other_sq(1).", "sq(2)."], sq(_), L)), L,
     [[sq(1), sq(2)]]).

law((with([":- set_prolog_flag(double_quotes, atom).", ":- X = \"abc\", note(X)."], L),
     current_prolog_flag(double_quotes, F)), L-F,
    [[abc]-atom]).
law((with([":- op(200, xfx, =+=).", ":- X = (a =+= b), note(X)."], [X])), X, [a=+=b]).
law(with([":- prolog_load_context(module, M), note(M)."], L), L, [[user]]).
law(with([":- prolog_load_context(source, F), file_base_name(F, B), note(B)."], L), L, [['text.pl']]).
law(with([":- prolog_load_context(directory, D), ( place(D) -> note(same) ; note(other) )."], L), L,
    [[same]]).
law(with([":- source_location(F, L), file_base_name(F, B), note(B:L)."], L), L, [['text.pl':1]]).
law(with(["", ":- prolog_load_context(term_position, P), stream_position_data(line_count, P, L), note(L)."],
     L), L,
    [[2]]).
law(with([":- prolog_load_context(variable_names, V), length(V, N), note(N)."], L), L, [[2]]).
law(with([":- prolog_load_context(dialect, D), note(D)."], L), L, [[swi]]).
law(prolog_load_context(source, _), x, []).
law((file('v1.pl', [":- initialization(note(done)).", ":- prolog_load_context(source, F), file_base_name(F, B), note(B)."]),
     notes(_),
     file('text.pl', [":- place(D), directory_file_path(D, 'v1.pl', P), load_files(P, [silent(true)]), prolog_load_context(source, F), file_base_name(F, B), note(B)."]),
     load('text.pl'), notes(L)), L,
    [['v1.pl', done, 'text.pl']]).
law(clauses([":- encoding(utf8).", "en('é')."], en(_), L), L, [[en(é)]]).
law((open_string("st(1). st(2).", S), load_files(user:from_stream, [stream(S), silent(true)]), close(S),
     findall(X, st(X), L)), L,
    [[1, 2]]).
law((file('c1.pl', ["c1(1)."]), path('c1.pl', P), G = (consult(P), c1(X)), call(G)), X, [1]).
law((file('ld.pl', ["#!/usr/bin/env swipl", "hash(1)."]), load('ld.pl'), hash(X)), X, [1]).

:- initialization(( check_laws(loading), place(D), delete_directory_and_contents(D), halt )).
