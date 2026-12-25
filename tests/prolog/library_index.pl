% What the index of a directory of libraries says, and goals that load a
% library.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(readutil)).
:- discontiguous law/3.

:- dynamic place/1.
:- initialization(( tmp_file(index, D), make_directory(D), assertz(place(D)) )).

path(Name, Path) :- place(D), atomic_list_concat([D, /, Name], Path).
write_file(Name, Text) :- path(Name, Path), setup_call_cleanup(open(Path, write, S), write(S, Text), close(S)).
empty :- place(D), directory_files(D, Fs),
    forall(( member(F, Fs), path(F, P), exists_file(P) ), delete_file(P)).
with(Files) :- empty, forall(member(N-T, Files), write_file(N, T)).
index(Terms) :- path('INDEX.pl', P), read_file_to_terms(P, Terms, []).
indexed(Files, Terms) :- with(Files), place(D), make_library_index(D), index(Terms).
one(Text, Terms) :- indexed(['a.pl'-Text], Terms).
shift(Name, By) :- path(Name, P), time_file(P, T0), T is T0+By, set_time_file(P, [], [modified(T)]).

law(one(":- module(m, [a/1, 'A b'/2, c/0, d//1, e/3]).", L), L,
    [[index(a(?), m, a), index('A b'(?,?), m, a), index(c, m, a), index(d(?,?,?), m, a), index(e(?,?,?), m, a)]]).
law(one(":- module(m, [(==>)/2, (dynamic)/1, {}/1, (-)/1, op(700, xfx, ==>), op(_, _, _)]).", L), L,
    [[index(==>(?,?), m, a), index(dynamic(?), m, a), index({}(?), m, a), index(-(?), m, a),
      index(op:op(700,xfx,==>), m, a)]]).
law(one("#!/usr/bin/env run\n% comment\n:- encoding(utf8).\n:- module('M n', [a/1]). a(", L), L, [[index(a(?), 'M n', a)]]).
law((member(T, ["# Title\n:- module(m, [a/1]).", "#\n:- module(m, [a/1]).", "\n#\n:- module(m, [a/1]).", "#"]), one(T, L)), L,
    [[index(a(?), m, a)], [index(a(?), m, a)], [], []]).
law(one(":- module(m, [a/1, a/1, _, a/_, l:b/1]).", L), L, [[index(a(?), m, a), index(a(?), m, a)]]).
law((member(T, ["", "a(1).", "a. :- module(m, [a/1]).", ":- module(m, [a/1", ":- module(m, [a/1], [])."
                , ":- module(m, [a/1|_]).", ":- module(m, a).", ":- module(_, [a/1]).", "module(m, [a/1]).",
                 ":- if(true). :- module(m, [a/1]). :- endif."]),
     one(T, L)), L, [[],[],[],[],[],[],[],[],[],[]]).
law(one(":- module(m, [a/1, b]).", _), x, raises(type_error(predicate_indicator, b))).
law(one(":- module(m, [a/1, b/c]).", _), x, raises(type_error(integer, c))).
law((catch(one(":- module(m, [a/1, b]).", _), _, true), path('INDEX.pl', P), exists_file(P)), x, []).

% Which files, and in which order.
modules(['b.pl'-":- module(b, [b/1]).", 'a.pl'-":- module(a, [a/1, b/1]).", 'a.prolog'-":- module(aa, [aa/1]).",
         'c.txt'-":- module(c, [c/1]).", '.d.pl'-":- module(d, [d/1])."]).
law((modules(Fs), indexed(Fs, L)), L, [[index(a(?), a, a), index(b(?), a, a), index(b(?), b, b), index(aa(?), aa, a)]]).
law((modules(Fs), with(Fs), place(D), make_library_index(D, ['b*', 'a.prolog', 'x*', 'c.txt']), index(L)), L,
    [[index(b(?), b, b), index(aa(?), aa, a), index(c(?), c, c)]]).
law((modules(Fs), with(Fs), place(D), make_library_index(D, []), index(L)), L, [[]]).
law((modules(Fs), with(Fs), place(D), make_library_index(D, []), catch(make_library_index(D, ['nosuch.pl']), error(existence_error(K, _), _), true)), K, [file]).
law((modules(Fs), with(Fs), place(D), make_library_index(D, 'a.pl')), x, []).
law((modules(Fs), with(Fs), place(D), make_library_index(D, [f(x)])), x, raises(type_error(string, f(x)))).

% It is written again only if something is newer.
law((modules(Fs), indexed(Fs, _), place(D), make_library_index(D, ['b.pl']), index(L), length(L, N)), N, [4]).
law((modules(Fs), indexed(Fs, _), shift('b.pl', 100), place(D), make_library_index(D, ['b.pl']), index(L)), L, [[index(b(?), b, b)]]).
law((modules(Fs), indexed(Fs, _), shift('INDEX.pl', -100), path('a.pl', P), delete_file(P), place(D), make_library_index(D), index(L)), L,
    [[index(b(?), b, b), index(aa(?), aa, a)]]).

% A directory can say itself how.
law((with(['MKINDEX.pl'-":- prolog_load_context(directory, D), make_library_index(D, ['b.*']).", 'a.pl'-":- module(a, [a/1]).", 'b.pl'-":- module(b, [b/1])."]),
     place(D), make_library_index(D), index(L)), L, [[index(b(?), b, b)]]).

law((path(nosuch, P), make_library_index(P)), x, [x]).
law((path('a.pl', P), write_file('a.pl', "a."), make_library_index(P)), x, [x]).
law(make_library_index(_), x, raises(instantiation_error)).

own(1).
own(2).
law(autoload_call(own(X)), X, [1, 2]).
law(autoload_call((own(X), !)), X, [1]).
law(autoload_call(subtract([a, b], [a], X)), X, [[b]]).
law((autoload_call(index_m:sumlist([1, 2], X)), predicate_property(index_m:sumlist(_, _), defined)), X, [3]).
law(autoload_call(no_such(1)), x, []).
law(autoload_call(index_m:no_such(1)), x, []).
law(autoload_call((true, no_such(1))), x, raises(existence_error(procedure, no_such/1))).
law(autoload_call(_), x, raises(instantiation_error)).
law(autoload_call(1), x, raises(type_error(callable, 1))).
law(autoload_call("a"), x, raises(type_error(callable, "a"))).
law(autoload_call([]), x, raises(type_error(callable, []))).
law(autoload_call(throw(own)), x, throws(own)).

law(gc_file_search_cache(1), x, [x]).
law(gc_file_search_cache(_), x, raises(instantiation_error)).
law(gc_file_search_cache(a), x, raises(type_error(evaluable, a/0))).

finish :- empty, place(D), delete_directory(D).
:- initialization(( check_laws(library_index), finish, halt )).
