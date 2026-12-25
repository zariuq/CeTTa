% What library(prolog_source) reads from the text of a program, which syntax
% holds there, and where files are.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(prolog_source)).
:- discontiguous law/3.

:- multifile user:file_search_path/2, user:term_expansion/2, prolog:xref_source_identifier/2,
             prolog:xref_open_source/2, prolog:xref_close_source/2, prolog:alternate_syntax/4,
             prolog_source:requires_library/2.
:- dynamic user:file_search_path/2, user:term_expansion/2, place/1, rewriting/1, seen/1.

:- initialization(( tmp_file(source, D), make_directory(D), assertz(place(D)),
                    atom_concat(D, '/below', B), make_directory(B) )).

user:file_search_path(source_place, D) :- place(D).
user:file_search_path(source_below, source_place(below)).

path(Name, Path) :- place(D), atomic_list_concat([D, /, Name], Path).
write_file(Name, Text) :- path(Name, Path), setup_call_cleanup(open(Path, write, S), write(S, Text), close(S)).
local(Path, Name) :- path('', D), atom_concat(D, Name, Path).
empty :- forall(( member(D, ['.', below]), path(D, P), directory_files(P, Fs), member(F, Fs), atomic_list_concat([P, /, F], Q), exists_file(Q) ), delete_file(Q)).
with(Files) :- empty, forall(member(N-T, Files), write_file(N, T)).

% terms(+Source, -Terms): all terms with the module that they are read in, and
% error for what is none.
terms(Source, Terms) :-
    setup_call_cleanup(prolog_open_source(Source, In), to_end(In, Terms), prolog_close_source(In)).
to_end(In, Terms) :-
    catch(prolog_read_source_term(In, Term, Expanded, [syntax_errors(error)]), error(syntax_error(_), _), Term = error),
    (   Term == end_of_file -> Terms = []
    ;   Term == error -> Terms = [error|More], to_end(In, More)
    ;   prolog_load_context(module, M),
        ( Expanded == Term -> T = M:Term ; T = M:(Term->Expanded) ),
        Terms = [T|More], to_end(In, More)
    ).
of_text(Text, Terms) :- setup_call_cleanup(open_string(Text, S), terms(S, Terms), close(S)).
state(M, Ops, Style) :-
    prolog_load_context(module, M), findall(P-T, current_op(P, T, ===>), Ops),
    ( style_check(?(singleton)) -> Style = on ; Style = off ).

% Paths as terms.
law(path_segments_atom(a/b/c, X), X, ['a/b/c']).
law(path_segments_atom(a/(b/c), X), X, ['a/b/c']).
law(path_segments_atom(a, X), X, [a]).
law(path_segments_atom("a"/1, X), X, ['a/1']).
law(path_segments_atom(X, 'a/b/c'), X, [a/b/c]).
law(path_segments_atom(X, '/a//b/'), X, [''/a/''/b/'']).
law(path_segments_atom(X, ''), X, ['']).
law(path_segments_atom(a/X, 'a/b'), X, [b]).
law(path_segments_atom(a/b, 'a/c'), x, []).
law(path_segments_atom(a/_, _), x, raises(type_error(file_path, a/_))).
law(path_segments_atom(f(x), _), x, raises(type_error(file_path, f(x)))).

% Names of files by the place where they are.
law((path('a.pl', F), file_name_on_path(F, N)), N, [source_place(a)]).
law((path('below/b.pl', F), file_name_on_path(F, N)), N, [source_below(b)]).
law((path('below/b.txt', F), file_name_on_path(F, N)), N, [source_below('b.txt')]).
law(file_name_on_path('/no such place/b.pl', N), N, ['/no such place/b.pl']).
law((path(below, D), file_alias_path(A, D)), A, [source_below]).
law((file_alias_path(source_below, D), local(D, N)), N, ['below/']).
law((findall(A, file_alias_path(A, _), As), nth1(I, As, source_below), nth1(J, As, source_place), I < J), x, [x]).
law(file_alias_path(no_such_alias, _), x, []).

law((working_directory(D, D), file_alias_path('.', E), D == E), x, [x]).

% The name of a source.
law((with(['a.pl'-"a."]), prolog_canonical_source(source_place(a), F), local(F, N)), N, ['a.pl']).
law((with([]), prolog_canonical_source(source_place(a), _)), x, []).
law(prolog_canonical_source(user, X), X, [user]).
law(prolog_canonical_source(user_input, X), X, [user_input]).
law((open_string("a.", S), prolog_canonical_source(S, X), X == S), x, [x]).
prolog:xref_source_identifier(kept(X), X).
law(prolog_canonical_source(kept(it), X), X, [it]).

% Terms, and the syntax that directives ask for.
law(of_text("a. b(X, _Y, X). c :- d.", L), L, [[user:a, user:b(X,_,X), user:(c:-d)]]).
law(of_text(":- op(700, xfx, ===>). a(b ===> c).", L), L, [[user:(:-op(700,xfx,===>)), user:a('===>'(b,c))]]).
law((of_text(":- user:op(700, xfx, ===>). a(b ===> c).", L), length(L, N)), N, [2]).
law((of_text(":- op(700, xfx, ===>). :- op(0, xfx, ===>). a(b ===> c). a.", [_,_|L])), L, [[error, user:a]]).
law((of_text("a(b ===> c). a.", L)), L, [[error, user:a]]).
law(of_text(":- module(m, [a/1, op(700, xfx, ===>)]). a(b ===> c).", L), L,
    [[m:(:-module(m,[a/1,op(700,xfx,===>)])), m:a('===>'(b,c))]]).
law(of_text(":- set_prolog_flag(var_prefix, true). a(X, _Y). :- set_prolog_flag(var_prefix, false). a(X, X).", L), L,
    [[user:(:-set_prolog_flag(var_prefix,true)), user:a('X',_), user:(:-set_prolog_flag(var_prefix,false)), user:a(X,X)]]).
law(of_text(":- set_prolog_flag(double_quotes, codes). a(\"b\").", [_|L]), L, [[user:a("b")]]).
law(of_text("#!/bin/run it\na.", L), L, [[user:a]]).
law(of_text("a.\n#!/bin/run it\nb.", L), L, [[user:a, error]]).

% What a file exports is seen, whether it is loaded or not.
law((with(['a.pl'-":- module(a, [a/1, op(700, xfx, ===>)]).", 'b.pl'-":- use_module(a). a(b ===> c)."]),
     path('b.pl', F), terms(F, L)), L, [[user:(:-use_module(a)), user:a('===>'(b,c))]]).
law((with(['a.pl'-":- module(a, [a/1, op(700, xfx, ===>)]).", 'b.pl'-":- use_module(source_place(a), [op(_, _, ===>)]). a(b ===> c)."]),
     path('b.pl', F), terms(F, L), length(L, N)), N, [2]).
law((with(['a.pl'-":- module(a, [a/1, op(700, xfx, ===>)]).", 'b.pl'-":- use_module(source_place(a), [a/1]). a(b ===> c). d."]),
     path('b.pl', F), prolog_open_source(F, In), prolog_read_source_term(In, _, _, []),
     catch(prolog_read_source_term(In, _, _, [syntax_errors(error)]), error(syntax_error(E), _), true), prolog_close_source(In)),
    E, [operator_expected]).
law(\+ current_module(a), x, [x]).
law((with(['a.pl'-":- op(700, xfx, ===>).", 'b.pl'-":- use_module(source_place(a)). :- use_module(source_place(nosuch)). a."]),
     path('b.pl', F), terms(F, L), length(L, N)), N, [3]).

% Closing gives back what was there.
law((state(M0, O0, S0), of_text(":- module(m, [op(700, xfx, ===>)]). :- style_check(-singleton). a.", _), state(M, O, S),
     M0-O0-S0 == M-O-S), x, [x]).
law((op(200, xfy, ===>), of_text(":- op(700, xfx, ===>). :- op(100, yfx, ===>).", _), state(_, O, _), op(0, xfy, ===>)), O, [[200-xfy]]).
law((open_string("a. b.", S), prolog_open_source(S, In), prolog_read_source_term(In, T, _, []), prolog_close_source(In),
     read(S, T1)), T-T1, [a-b]).
law((with(['a.pl'-"a. b."]), path('a.pl', F), prolog_open_source(F, In), prolog_close_source(In), is_stream(In)), x, []).
law(prolog_close_source(_), x, raises(instantiation_error)).
law(prolog_close_source(no_stream), x, raises(existence_error(stream, no_stream))).
law((path('nosuch.pl', F), catch(prolog_open_source(F, _), error(existence_error(K, _), _), true)), K, [source_sink]).
law(prolog_open_source(_, _), x, raises(instantiation_error)).

% Two that are open.
law((open_string(":- module(m1, []). a.", S1), open_string(":- module(m2, []). a.", S2),
     prolog_open_source(S1, _), prolog_read_source_term(S1, _, _, []), prolog_open_source(S2, _),
     prolog_read_source_term(S2, _, _, []), prolog_load_context(module, M), prolog_close_source(S2),
     prolog_load_context(module, N), prolog_close_source(S1), prolog_load_context(module, O)), M-N-O, [m2-m1-user]).

% Sources that are no files.
prolog:xref_open_source(memory(Text), S) :- open_string(Text, S).
prolog:xref_close_source(memory("a."), S) :- assertz(seen(closed)), close(S).
law((terms(memory("a. b."), L)), L, [[user:a, user:b]]).
law((retractall(seen(_)), terms(memory("a."), L), findall(X, seen(X), Xs)), L-Xs, [[user:a]-[closed]]).
law((prolog_open_source(memory("a. b."), S), prolog_close_source(S), is_stream(S)), x, []).

% Rewriting, and where the hooks are told that the term is.
user:term_expansion(X, _) :- rewriting(place), X \== end_of_file, nonvar(X),
    prolog_load_context(module, M), prolog_load_context(term, T),
    ( source_location(F, L) -> local(F, N) ; N = none, L = none ),
    ( prolog_load_context(source, G) -> local(G, H) ; H = none ),
    assertz(seen(at(M, N, L, H, T))), fail.
user:term_expansion(two, [one,(:-op(700, xfx, ===>)),three]) :- rewriting(two).
user:term_expansion(end_of_file, _) :- rewriting(end), assertz(seen(end)), fail.
user:term_expansion(bad, _) :- rewriting(bad), throw(bad).
rewritten(Way, Goal) :- setup_call_cleanup(( retractall(seen(_)), assertz(rewriting(Way)) ), once(Goal), retractall(rewriting(_))).
law((rewritten(two, of_text("two. a(b ===> c).", L))), L, [[user:(two->[one,(:-op(700,xfx,===>)),three]), user:a('===>'(b,c))]]).
law((with(['a.pl'-":- module(m, []).\n\na.\n"]), path('a.pl', F), rewritten(place, terms(F, _)), findall(S, seen(S), L)), L,
    [[at(user,'a.pl',1,'a.pl',(:-module(m,[]))), at(m,'a.pl',3,'a.pl',a)]]).
law((rewritten(place, of_text("a.", _)), findall(S, seen(S), L)), L, [[at(user,none,none,none,a)]]).
law((rewritten(end, ( open_string("a. b. ", S), prolog_open_source(S, In), prolog_read_source_term(In, _, _, []),
                      prolog_close_source(In) )), findall(X, seen(X), L)), L, [[end]]).
law((rewritten(bad, ( open_string("bad. b.", S), prolog_open_source(S, In), catch(prolog_read_source_term(In, _, _, []), B, true),
                      prolog_read_source_term(In, T, _, []), prolog_close_source(In) ))), B-T, [bad-b]).
law((with(['a.pl'-"a.\nb."]), path('a.pl', F), prolog_open_source(F, In), prolog_read_source_term(In, _, _, []),
     prolog_read_source_term(In, _, _, []), source_location(_, L), prolog_close_source(In),
     ( source_location(_, _) -> A = still ; A = gone )), L-A, [2-gone]).

% A term somewhere in a text.
at(Text, Options, Term) :- setup_call_cleanup(open_string(Text, S), read_source_term_at_location(S, Term, Options), close(S)).
law(at("a. b. c.", [], T), T, [a]).
law(at("a. b. c.", [offset(3)], T), T, [b]).
law(at("a.\nb.\nc.", [line(2)], T), T, [b]).
law(at("a.\nb.\nc.", [line(9)], T), T, [end_of_file]).
law(at("a ===> b.", [], T), T, []).
law(at("a ===> b.", [operators([op(700, xfx, ===>)])], T), T, ['===>'(a,b)]).
law((at("a ===> b.", [operators([op(700, xfx, ===>)])], _), current_op(P, _, ===>)), P, []).
law(at("a ===> b.", [error(_:E)], T), T-E, [_-"Syntax error: Operator expected"]).
law(at("a.", [error(E)], T), T-E, [a-_]).
law(at("a(X, Y).", [line(1), variable_names(V), subterm_positions(P)], T), T-V-P,
    [a(X,Y)-['X'=X,'Y'=Y]-term_position(0,7,0,1,[2-3,5-6])]).
prolog:alternate_syntax(arrows, _, op(700, xfx, =+=>), op(0, xfx, =+=>)).
law(at("a =+=> b.", [], T), T, ['=+=>'(a,b)]).
law(at("a =+=> =+=> b.", [], T), T, []).
law((at("a =+=> b.", [], _), current_op(P, _, =+=>)), P, []).

% The directives at the beginning of a file.
directives(Text, Ds) :- with(['a.pl'-Text]), path('a.pl', F), prolog_file_directives(F, Ds, [silent(true)]).
law(directives(":- a. :- b(_). c. :- d.", L), L, [[(:-a), (:-b(_))]]).
law(directives(":- module(m, [op(700, xfx, ===>)]). :- a(b ===> c).", [_, L]), L, [(:-a('===>'(b,c)))]).
law(directives(":- if(true). :- a. :- else. :- b. :- endif. :- c.", L), L, [[(:-a), (:-c)]]).
law(directives(":- if(fail). :- a. :- elif(true). :- b. :- elif(true). :- c. :- endif.", L), L, [[(:-b)]]).
law(directives(":- if(no_such_predicate). :- a. :- endif. :- c.", L), L, [[(:-c)]]).
law(directives(":- if(\\+ current_prolog_flag(bounded, false)). :- a. :- else. :- b. :- endif.", L), L, [[(:-b)]]).
law(directives(":- a b. :- c.", L), L, [[(:-c)]]).
law(directives("", L), L, [[]]).
law((with(['a.pl'-""]), prolog_file_directives(source_place(a), _, [canonical_source(S)]), local(S, N)), N, ['a.pl']).
law((with([]), path('a.pl', F), prolog_file_directives(F, _, [])), x, []).

% The sources in a directory.
files(['a.pl'-"", 'b.prolog'-"", 'c.txt'-"", d-"", 'below/e.pl'-""]).
sources(Options, Names) :-
    files(Fs), with(Fs), directory_source_files(source_place('.'), L0, Options),
    findall(N, ( member(F, L0), local(F, N) ), L1), msort(L1, Names).
law(sources([if(true)], L), L, [['a.pl','b.prolog']]).
law(sources([if(true), recursive(true)], L), L, [['a.pl','b.prolog','below/e.pl']]).
law((path(nosuch, D), catch(directory_source_files(D, _, [if(true)]), error(existence_error(K, _), _), true)), K, [source_sink]).
law(directory_source_files(_, _, []), x, raises(instantiation_error)).

:- initialization(( check_laws(source_terms), empty, place(D), atom_concat(D, '/below', B),
                    delete_directory(B), delete_directory(D), halt )).
