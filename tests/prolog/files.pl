% Names of files, patterns, directories, links and times, and what a stream
% says of itself.
:- use_module(laws).
:- use_module(library(filesex)).
:- use_module(library(ansi_term)).
:- discontiguous law/3.

:- dynamic place/1.
:- tmp_file(files, D), make_directory(D), assertz(place(D)).
at(Name, Path) :- place(D), directory_file_path(D, Name, Path).
put_file(Name, Text) :- at(Name, P), setup_call_cleanup(open(P, write, S), write(S, Text), close(S)).
text_of(Name, T) :- at(Name, P), read_file_to_string(P, T, []).
names(Name, Es) :- at(Name, P), directory_files(P, Es0), subtract(Es0, ['.', '..'], Es1), msort(Es1, Es).

law(directory_file_path(a, b, P), P, ['a/b']).
law(directory_file_path('a/', b, P), P, ['a/b']).
law(directory_file_path(a, '/b', P), P, ['/b']).
law(directory_file_path('.', b, P), P, [b]).
law(directory_file_path('', b, P), P, [b]).
law(directory_file_path(D, F, 'a/b'), D-F, [a-b]).
law(directory_file_path(D, F, b), D-F, [('.')-b]).
law(directory_file_path(a, F, 'a/b/c'), F, ['b/c']).
law(directory_file_path(a, _, ab), x, []).
law(directory_file_path(D, b, 'a/b'), D, [a]).
law(relative_file_name('/a/b/c', '/a/d', R), R, ['b/c']).
law(relative_file_name('/a/b', '/a/b', R), R, ['.']).
law(relative_file_name(A, '/a/b', '../c'), A, ['/c']).
law(file_base_name('/a/b.c', B), B, ['b.c']).
law(file_base_name('a/', B), B, [a]).
law(file_base_name('/', B), B, [/]).
law(file_directory_name('/a/b', B), B, ['/a']).
law(file_directory_name('a', B), B, ['.']).
law(file_directory_name('/a/b/', B), B, ['/a']).
law(file_name_extension(B, E, 'a.b.c'), B-E, ['a.b'-c]).
law(file_name_extension(a, b, F), F, ['a.b']).
law(file_name_extension(a, '.b', F), F, ['a.b']).
law(file_name_extension('a.b', b, F), F, ['a.b']).
law(file_name_extension(B, b, 'a.c'), B, []).
law(is_absolute_file_name('/a'), x, [x]).
law(is_absolute_file_name(a), x, []).

law(wildcard_match("*.pl", "foo.pl"), x, [x]).
law(wildcard_match("*.pl", "foo.plx"), x, []).
law(wildcard_match("[a-c]?.{pl,txt}", "b1.txt"), x, [x]).
law(wildcard_match("[a-c]?.{pl,txt}", "d1.txt"), x, []).
law(wildcard_match("FOO", "foo", [case_sensitive(false)]), x, [x]).
law(wildcard_match("\\*", "*"), x, [x]).
law(wildcard_match("[a", "a"), x, raises(syntax_error('Unmatched \'[\''))).
law(expand_file_name('{a,b}c', L), L, [[]]).
law((put_file('w1.x', a), put_file('w2.x', a), at('w*.x', P), expand_file_name(P, L),
     maplist(file_base_name, L, Bs)), Bs,
    [['w1.x', 'w2.x']]).

law((at('d1/d2/d3', P), make_directory_path(P), exists_directory(P)), x, [x]).
law((at('d1/d2/d3', P), make_directory_path(P), make_directory_path(P)), x, [x]).
law((put_file(plain, a), at('plain/d', P), catch(make_directory_path(P), error(E, _), true), E =.. [N|_]),
     N,
    [existence_error]).
law((put_file(c1, "text"), at(c1, A), at(c2, B), copy_file(A, B), text_of(c2, T)), T, ["text"]).
law((at(e1, P), make_directory(P), put_file('e1/f', a), delete_directory_contents(P), names(e1, L)), L,
     [[]]).
law((at(e2, P), make_directory(P), put_file('e2/f', a), delete_directory_and_contents(P),
     \+ exists_directory(P)), x,
    [x]).
law((at(nosuch, P), catch(delete_directory_and_contents(P), error(E, _), true), functor(E, N, A)), N/A,
    [existence_error/2]).
law((at(e3, P), make_directory(P), catch(make_directory(P), error(E, _), true), functor(E, N, A)), N/A,
    [existence_error/2]).
law((put_file(l1, "linked"), at(l1, A), at(l2, B), link_file(A, B, symbolic), text_of(l2, T)), T,
     ["linked"]).
law((put_file(l3, "x"), at(l3, A), at(l4, B), link_file(A, B, hard), delete_file(A), text_of(l4, T)), T,
    ["x"]).
law(link_file(a, b, nosuch), x, raises(domain_error(link_type, nosuch))).
law((at(k1, P), make_directory(P), put_file('k1/f', a), at(k2, Q), link_file(P, Q, symbolic),
     delete_directory_and_contents(Q), names(k1, L)), L,
    [[f]]).
law((put_file(m1, a), at(m1, P), set_time_file(P, [], [modified(1000000)]), time_file(P, T)), T, [1.0e+06]).
law((put_file(m1, a), at(m1, P), set_time_file(P, [], [modified(1000000), access(2000000)]),
     set_time_file(P, L, []), memberchk(modified(M), L), memberchk(access(A), L)), M-A,
    [1.0e+06-2.0e+06]).
law((put_file(m1, a), at(m1, P), set_time_file(P, _, [modified(a)])), x, raises(type_error(time, a))).
law((put_file(m2, a), at(m2, P), chmod(P, foo)), x, raises(domain_error(posix_file_mode, foo))).
law((at(t1, P), make_directory(P), put_file('t1/a.x', a), put_file('t1/b.y', a),
     directory_member(P, F, [extensions([x])]), file_base_name(F, B)), B,
    ['a.x']).
law((put_file(s1, "abc"), at(s1, P), size_file(P, N)), N, [3]).
law((exists_file('/no/such/file')), x, []).
law((open('/no/such/file', read, _)), x, raises(existence_error(source_sink, '/no/such/file'))).
law((put_file(z1, a), at(z1, P), at(z2, Q), rename_file(P, Q), text_of(z2, T), \+ exists_file(P)), T,
     ["a"]).

law((put_file(p1, "ab\ncd"), at(p1, P), open(P, read, S, [alias(named)]), stream_property(X, alias(named)),
     get_char(X, C), close(S)), C,
    [a]).
law((put_file(p1, "ab\ncd"), at(p1, P), open(P, read, S), read_string(S, 4, _), line_count(S, L),
     line_position(S, C), character_count(S, N), close(S)), L-C-N,
    [2-1-4]).
law((put_file(p1, "ab"), at(p1, P), open(P, read, S), (stream_property(S, tty(true)) -> R = yes ; R = no),
     close(S)), R,
    [no]).
law((put_file(p1, "ab"), at(p1, P), open(P, read, S), set_stream(S, tty(true)),
     (stream_property(S, tty(T)) -> true ; T = none), set_stream(S, tty(false)),
     (stream_property(S, tty(U)) -> true ; U = none), close(S)), T-U,
    [true-none]).
law((put_file(p1, "ab"), at(p1, P), open(P, read, S), call_cleanup(set_stream(S, tty(1)), close(S))), x,
     [x]).
law((stream_property(S, alias(user_output)), format(S, "", [])), x, [x]).
law((format(current_output, "", [])), x, [x]).
law((with_output_to(string(T), (current_output(S), format(S, "a", []), format(current_output, "b", [])))),
     T,
    ["ab"]).
law((put_file(p2, ""), at(p2, P), open(P, write, S, [alias(current_output)]), close(S)), x,
    raises(permission_error(open, source_sink, alias(current_output)))).
coloured(Attributes, Format, Args, T) :-
    set_prolog_flag(color_term, true),
    at(colour, P), open(P, write, S), set_stream(S, tty(true)), current_output(Old),
    setup_call_cleanup(set_output(S), ansi_format(Attributes, Format, Args), (set_output(Old), close(S))),
    text_of(colour, T).
law(coloured([bold], "x ~w", [1], T), T, ["\u001B[1mx 1\u001B[0m"]).
law(coloured([fg(red), bg(blue)], "x", [], T), T, ["\u001B[31;44mx\u001B[0m"]).
law(coloured([hfg(green)], "x", [], T), T, ["\u001B[92mx\u001B[0m"]).
law(coloured(underline, "x", [], T), T, ["\u001B[4mx\u001B[0m"]).
law(coloured([fg('#ff000a')], "x", [], T), T, ["\u001B[38;2;255;0;10mx\u001B[0m"]).
law(coloured([], "x", [], T), T, ["x"]).
law(coloured([nosuch], "x", [], T), T, raises(domain_error(sgr_code, nosuch))).
law(coloured([fg(nosuch)], "x", [], T), T, raises(domain_error(sgr_code, fg(nosuch)))).
law(with_output_to(string(T), ansi_format([bold], "x", [])), T, ["x"]).

:- initialization(( check_laws(files), place(D), delete_directory_and_contents(D), halt )).
