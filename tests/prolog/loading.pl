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

% Where files are. An alias has places, and user:file_search_path/2 names them.
:- multifile user:file_search_path/2, user:library_directory/1.
:- dynamic user:file_search_path/2, user:library_directory/1.
directory(Name) :- path(Name, P), ( exists_directory(P) -> true ; make_directory(P) ).
module_file(Name, Module, Predicate, Value) :-
    format(string(Header), ":- module(~q, [~q/1]).", [Module, Predicate]), format(string(Fact), "~q(~q).", [Predicate, Value]),
    file(Name, [Header, Fact]).
:- directory(sub), directory('sub/deep'), directory(other),
    module_file('sub/first.pl', first_of_sub, sub1, sub), module_file('other/first.pl', first_of_other, other1, other),
    module_file('sub/deep/second.pl', second_of_deep, deep2, deep), module_file('sub/third.pl', third_of_sub, sub3, sub),
    module_file('sub/ordsets.pl', no_ordsets, no_ordsets, sub), module_file('sub/heaps.pl', no_heaps, no_heaps, sub),
    module_file('sub/fourth.pl', fourth_of_sub, sub4, sub),
    module_file('sub/fifth.pl', fifth_of_sub, sub5, sub), file('sub/plain.pl', ["plain(1)."]), file('sub/part.pl', ["part(2)."]).
user:file_search_path(mine, D) :- path(sub, D).
user:file_search_path(inner, mine(deep)).
user:file_search_path(both, D) :- path(sub, D).
user:file_search_path(both, D) :- path(other, D).
user:file_search_path(circle, circle(x)).
answers(Goal, Lines, X, L) :- file('ask.pl', Lines), load('ask.pl'), findall(X, user:Goal, L).

law(answers(sub1(X), [":- use_module(sub/first)."], X, L), L, [[sub]]).
law(answers(plain(X), [":- ensure_loaded(sub/'plain.pl')."], X, L), L, [[1]]).
law(answers(sub1(X), [":- use_module(mine(first))."], X, L), L, [[sub]]).
law(answers(deep2(X), [":- use_module(mine(deep/second))."], X, L), L, [[deep]]).
law(answers(deep2(X), [":- use_module(inner(second))."], X, L), L, [[deep]]).
law(answers(part(X), [":- include(mine(part))."], X, L), L, [[2]]).
law(answers(t1(X), ["t1(1).", ":- [mine(plain), mine(nosuch)].", "t1(2)."], X, L), L, [[1, 2]]).
% The first of the places that has the file.
law((user:use_module(both(first), []), findall(M, ( current_module(M), memberchk(M, [first_of_sub, first_of_other]) ), Ms)), Ms, [[first_of_sub]]).
law(use_module(mine(first), [sub1/1 as name1]), x, [x]).
law(user:use_module(nosuch(first)), x, raises(existence_error(source_sink, nosuch(first)))).
law(user:use_module(mine(nosuch)), x, raises(existence_error(source_sink, mine(nosuch)))).
law(user:use_module(circle(first)), x, raises(loop_error(circle(first)))).
law(user:use_module(mine(first, second)), x, raises(existence_error(source_sink, mine(first, second)))).
law(user:use_module(1), x, raises(type_error(string, 1))).
law(user:use_module('a\000\b'), x, raises(representation_error(nul_terminated_string('a\000\b')))).
law(user:load_files(mine(nosuch), [if(exists)]), x, [x]).
law(user:[nosuch_file], x, raises(existence_error(source_sink, nosuch_file))).
law(user:consult(17), x, raises(existence_error(source_sink, '17'))).
law((exists_source(mine(first)), \+ exists_source(mine(nosuch))), x, [x]).

% A place that a program puts before the others hides a library, one after them does not.
law(( path(sub, D), assertz(user:file_search_path(library, D)), answers(ord_union([a], [b], X), [":- use_module(library(ordsets))."], X, L),
      retract(user:file_search_path(library, D)) ), L, [[[a, b]]]).
law(( path(sub, D), asserta(user:file_search_path(library, D)), answers(no_heaps(X), [":- use_module(library(heaps))."], X, L),
      retract(user:file_search_path(library, D)) ), L, [[sub]]).
law(( path(sub, D), assertz(user:library_directory(D)), answers(sub3(X), [":- use_module(library(third))."], X, L),
      retract(user:library_directory(D)) ), L, [[sub]]).

% The end of a text is the first sentence that a hook sees.
law(( retractall(user:term_expansion(_, _)), clauses(["end1(1).", "term_expansion(end1(_), end1(2))."], end1(_), L), retractall(user:term_expansion(_, _)) ),
    L, [[end1(1)]]).

% What comes with the first call, from a file that an alias names.
law(answers(ask4(X), [":- module(ask4, [ask4/1]).", ":- autoload(mine(fourth)).", "ask4(X) :- sub4(X)."], X, L), L, [[sub]]).
law(answers(ask5(X), [":- module(ask5, [ask5/1]).", ":- autoload(mine(fifth), [sub5/1]).", "ask5(X) :- sub5(X)."], X, L), L, [[sub]]).
law(( Lines = [":- module(ask6, [ask6/1]).", ":- autoload(library(gensym), [gensym/2]).", "ask6(X) :- gensym(ask6, X)."],
      answers(ask6(X), Lines, X, L), answers(ask6(X), Lines, X, M) ), L-M, [[ask61]-[ask62]]).
law(answers(ask7(X), [":- module(ask7, [ask7/1]).", ":- autoload(library(lists), [last/2]).", ":- autoload(library(gensym), [last/2]).",
                      "ask7(X) :- last([1, 2], X)."], X, L), L, [[2]]).

% One import that clashes does not keep the others away.
giver(both1, [":- module(both1, [p1/1, q1/1]).", "p1(1).", "q1(1)."]).
giver(both2, [":- module(both2, [r1/1, p1/1, s1/1]).", "p1(2).", "r1(2).", "s1(2)."]).
taken(Module, Options, [A, B, C, D]) :-
    forall(giver(File, Lines), file(File, Lines)), path(both1, P1), path(both2, P2),
    load_files(Module:P1, [silent(true)]), load_files(Module:P2, [silent(true)|Options]),
    Module:p1(A), Module:q1(B), Module:r1(C), Module:s1(D).
law(taken(taker1, [], L), L, [[1, 1, 2, 2]]).
law(taken(taker2, [imports([r1/1, p1/1, s1/1])], L), L, [[1, 1, 2, 2]]).
law(taken(taker3, [imports(except([p1/1]))], L), L, [[1, 1, 2, 2]]).
law((assertz(taker4:p1(0)), taken(taker4, [], L)), L, [[0, 1, 2, 2]]).
law((assertz(taker5:p1(0)), taken(taker5, [imports([r1/1, p1/1, s1/1])], L)), L, [[0, 1, 2, 2]]).

% What a program has asserted stays with what a text adds, if the text declares
% the predicate first.
law((assertz(user:ad1(own)), clauses([":- dynamic ad1/1.", "ad1(text)."], ad1(X), L0), msort(L0, L)), L, [[ad1(own), ad1(text)]]).
law((assertz(user:ad2(own)), clauses([":- discontiguous ad2/1.", "ad2(text)."], ad2(X), L0), msort(L0, L)), L, [[ad2(own), ad2(text)]]).
law((assertz(user:ad3(own)), clauses(["ad3(text)."], ad3(X), L)), L, [[ad3(text)]]).
law((assertz(user:ad4(own)), clauses([":- dynamic ad4/1."], ad4(X), L)), L, [[ad4(own)]]).
law((file('one.pl', [":- dynamic ad5/1.", "ad5(one)."]), load('one.pl'),
     clauses([":- dynamic ad5/1.", "ad5(two)."], ad5(X), L)), L, [[ad5(two)]]).

% What the system asks a program exists from the start.
law(( member(P, [exception(_, _, _), expand_query(_, _, _, _), expand_answer(_, _), prolog_load_file(_, _), resource(_, _), resource(_, _, _),
                 message_hook(_, _, _), portray(_)]), \+ ( predicate_property(user:P, (dynamic)), predicate_property(user:P, (multifile)), \+ clause(user:P, _) ) ),
    P, []).
law(( member(P, [prolog_list_goal(_), message_property(_, _)]), predicate_property(user:P, (multifile)), \+ predicate_property(user:P, (dynamic)), \+ user:P ), x, [x, x]).
law((user:prolog_file_type(X, prolog), X \== qlf), X, [pl, prolog]).
law((user:file_search_path(app_data, X)), X, [user_app_data('.'), common_app_data('.')]).
law(once(clause(user:file_search_path(library, X), true)), X, [app_config(lib)]).


% A module can export what the system defines. Whoever imports it has it already,
% and it comes before what a program says about loading.
law(answers((lent1(X), memberchk(Y, [a]), exists_source(library(lists))),
            [":- module(lends, [exists_source/1, memberchk/2, plus/3, lent1/1]).", "lent1(1)."], X-Y, L), L, [[1-a]]).
law(lends:memberchk(X, [b]), X, [b]).
giver(redefines, [":- module(redefines, [exists_source/1, plus/3, own1/1]).", ":- redefine_system_predicate(plus(_, _, _)).",
                  "exists_source(mine).", "plus(mine, mine, mine).", "own1(X) :- exists_source(X)."]).
law((giver(redefines, Lines), file(redefines, Lines), path(redefines, P), takes:use_module(P), takes:exists_source(X), takes:plus(_, Y, _)),
    X-Y, [mine-mine]).
% A declaration that names them gives them to the file, one that does not leaves
% them to the system.
giver(redefines2, [":- module(redefines2, [memberchk/2, upcase_atom/2, exists_source/1, own2/1]).", ":- redefine_system_predicate(upcase_atom(_, _)).",
                   ":- initialization(note(loaded), now).", "memberchk(_, mine).", "upcase_atom(_, mine).", "exists_source(mine).", "own2(mine)."]).
using(Name, Declaration, L, Notes) :-
    notes(_), forall(giver(File, Lines), file(File, Lines)),
    format(string(Header), ":- module(~w, [use/4]).", [Name]),
    answers(use(X, Y, Z, W), [Header, Declaration, "use(X, Y, Z, W) :- memberchk(a, X), upcase_atom(a, Y), findall(S, exists_source(S), Z), own2(W)."], X/Y/Z/W, L),
    notes(Notes).
law(using(uses1, ":- autoload(redefines2, [memberchk/2, upcase_atom/2, exists_source/1, own2/1]).", L, N), L-N, [[mine/mine/[mine]/mine]-[loaded]]).
law(using(uses2, ":- autoload(redefines2, [upcase_atom/2, own2/1]).\n:- multifile exists_source/1.", L, _), L, [[[a|_]/mine/[]/mine]]).
law(answers(lent2(X, Y), [":- module(lends2, [lent2/2]).", ":- autoload(redefines2).",
                         "lent2(X, Y) :- memberchk(a, [Y]), exists_source(library(lists)), own2(X)."], X-Y, L), L, [[mine-a]]).
giver(lends3, [":- module(lends3, [memberchk/2, own3/1]).", "own3(1)."]).
law(( giver(lends3, Lines), file(lends3, Lines),
      answers(lent3(X, Y), [":- module(lends4, [lent3/2]).", ":- autoload(lends3, [memberchk/2, own3/1]).",
                            "lent3(X, Y) :- memberchk(a, [Y]), own3(X)."], X-Y, L) ), L, [[1-a]]).
law(answers(memberchk(a, [X]), [":- autoload(library(lists), [memberchk/2])."], X, L), L, [[a]]).

% A file can export a name that it does not define. It can still be asked about.
law(( file('halfway.pl', [":- module(halfway, [present9/1, absent9/1]).", "present9(1)."]),
      with([":- autoload(halfway, [present9/1, absent9/1])."], _),
      findall(P, ( member(P, [defined, visible, imported_from(_), dynamic]), predicate_property(user:absent9(_), P) ), L),
      ( current_predicate(absent9/1) -> C = yes ; C = no ), present9(X) ), L/C/X, [[imported_from(halfway)]/no/1]).

% These flags hold for the text that sets them, and for what it loads.
flags(L) :- findall(V, ( member(F, [generate_debug_info, xref, optimise]), current_prolog_flag(F, V) ), L).
setting(S) :- S = ":- set_prolog_flag(generate_debug_info, false), set_prolog_flag(xref, true), set_prolog_flag(optimise, true).".
law((setting(S), with([S, ":- flags(L), note(L)."], N), flags(L)), N-L, [[[false, true, true]]-[true, false, false]]).
law((setting(S), file('inner.pl', [":- flags(L), note(L)."]), with([S, ":- include(inner).", ":- load(inner)."], N)), N,
    [[[false, true, true], [false, false, true]]]).
law((setting(S), file('inner.pl', [S]), with([":- include(inner).", ":- flags(L), note(L)."], N), flags(L)), N-L,
    [[[false, true, true]]-[true, false, false]]).

% A program's hooks see the program, not the libraries that it loads.
law(( assertz((system:term_expansion(T, _) :- nonvar(T), T = (H --> _), note(H), fail)),
      assertz((system:goal_expansion(G, _) :- must_be(callable, G), G = seen1(_), note(G), fail)),
      with(["seen2 --> [].", "seen3 :- seen1(_).", ":- use_module(library(heaps)), use_module(library(gensym))."], L),
      retractall(system:term_expansion(_, _)), retractall(system:goal_expansion(_, _)), list_to_heap([1-a], H), heap_size(H, N) ),
    L-N, [[seen2, seen1(_)]-1]).

:- initialization(( check_laws(loading), place(D), delete_directory_and_contents(D), halt )).
