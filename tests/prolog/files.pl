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
law(relative_file_name(A, '/a/d/', '../b/c'), A, ['/b/c']).
law(relative_file_name(A, '/a/d/', b), A, ['/a/b']).
law(relative_file_name(A, '/a/b', '/c/./d'), A, ['/c/./d']).
law((relative_file_name(A, '.', b), absolute_file_name(b, A)), x, [x]).
law((relative_file_name(A, '..', b), absolute_file_name(b, A)), x, [x]).
law((relative_file_name(A, 'd/', b), absolute_file_name(b, A)), x, [x]).
law((relative_file_name(A, 'd/e', b), absolute_file_name('d/b', A)), x, [x]).
law((relative_file_name(A, `d/e`, "b"), absolute_file_name('d/b', A)), x, [x]).
law(relative_file_name(A, 'http://a.b/c/d', '../e'), A, ['http://a.b/e']).
law(relative_file_name(_, _, b), x, raises(instantiation_error)).
law(relative_file_name(_, a, _), x, raises(instantiation_error)).
law(relative_file_name(_, f(x), b), x, raises(type_error(string, f(x)))).
law(relative_file_name(_, a, f(x)), x, raises(type_error(string, f(x)))).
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
law(is_absolute_file_name('res://a'), x, [x]).
law(is_absolute_file_name('r://a'), x, []).
law(is_absolute_file_name(f(x)), x, raises(type_error(string, f(x)))).
law((member(F, ['', /, //, 'd/', 'd/..', './f', 'a//b//', "s/t", [a, /, b]]),
     file_directory_name(F, D), file_base_name(F, B)), D-B,
    [('.')-'', (/)-(/), (/)-(/), ('.')-d, d-(..), ('.')-f, a-b, s-t, a-b]).
law(file_directory_name(_, _), x, raises(instantiation_error)).
law(file_base_name(f(x), _), x, raises(type_error(string, f(x)))).
law(file_name_extension(a, '', F), F, [a]).
law(file_name_extension(B, E, '.a'), B-E, [''-a]).
law(file_name_extension(B, E, 'a.b/c'), B-E, ['a.b/c'-'']).
law(file_name_extension(B, '.c', 'a.c'), B, [a]).
law(file_name_extension(_, _, _), x, raises(instantiation_error)).
law(directory_file_path(a, 'res://b', P), P, ['res://b']).
law(directory_file_path('.', _, 'res://b'), x, []).
law(absolute_file_name('/a/./b//c/../d', P), P, ['/a/b/d']).
law(absolute_file_name('/../a', P), P, ['/a']).
law(absolute_file_name(_, _), x, raises(instantiation_error)).
% An alias stands for the first of its places where there is something.
user:file_search_path(either, Place) :- member(Name, [left, right]), at(Name, Place).
:- forall(member(N, [left, right, 'right/y']), ( at(N, P), make_directory(P) )),
   put_file('right/x', a), put_file('left/own', a), put_file(own, a), put_file(only, a),
   put_file('left/told.pl', ':- told(x, []), told(only, [access(read)]), told(own, [access(read)]).\n').
law((member(F, [x, y, z]), absolute_file_name(either(F), P), place(D), directory_file_path(D, Name, P)), Name,
    ['right/x', 'right/y', 'left/z']).
law((absolute_file_name(either(x), P, []), place(D), directory_file_path(D, Name, P)), Name, ['left/x']).
law((at('left/x', L), absolute_file_name(either(x), L)), x, []).
% The names that the options allow, in order and each once.
names(File, Options, Names) :-
    place(D), working_directory(Old, D),
    call_cleanup(findall(Name, ( absolute_file_name(File, P, Options), atom_concat(D, Name, P) ), Names),
                 working_directory(_, Old)).
law((names(either(x), [extensions([pl, '', '.pl', pl]), solutions(all)], Ns), member(N, Ns)), N,
    ['/left/x.pl', '/left/x', '/right/x.pl', '/right/x']).
law(names('x.pl', [extensions(['', pl, txt]), solutions(all)], Ns), Ns, [['/x.pl', '/x.pl.txt']]).
law(names(either(y), [file_type(txt), solutions(all)], Ns), Ns, [['/left/y']]).
law(names(either(y), [solutions(all)], Ns), Ns, [['/left/y', '/right/y']]).
law((member(T, [regular, directory]), names(either(T), [file_type(T), file_errors(fail)], Ns)), T-Ns, [regular-['/left/regular'], directory-[]]).
law(names(either(y), [file_type(directory), solutions(all)], Ns), Ns, [['/right/y']]).
law(names(either(x), [access(exist), solutions(all)], Ns), Ns, [['/right/x']]).
law(names(either(y), [access(search), file_type(directory)], Ns), Ns, [['/right/y']]).
law(names(either('.'), [file_type(directory), access(write), solutions(all)], Ns), Ns, [['/left', '/right']]).
law((member(N, ['.', '..', 'left/.', '']), names(N, [extensions([pl])], Ns)), Ns,
    [['/..pl'], ['/...pl'], ['/left/..pl'], ['/.pl']]).
% Where a relative name starts. An alias is not concerned.
law((member(P, ['/none', '/none/', '/none/b', '/tmp', "/tmp/", '/']), member(F, [a, "b", c/d]),
     absolute_file_name(F, A, [relative_to(P)])), A,
    ['/a', '/b', '/c/d', '/none/a', '/none/b', '/none/c/d', '/none/a', '/none/b', '/none/c/d',
     '/tmp/a', '/tmp/b', '/tmp/c/d', '/tmp/a', '/tmp/b', '/tmp/c/d', '/a', '/b', '/c/d']).
law(absolute_file_name('/a', A, [relative_to(_)]), A, ['/a']).
law(absolute_file_name(a, _, [relative_to(_)]), x, raises(instantiation_error)).
law(absolute_file_name(a, _, [relative_to(f(x))]), x, raises(type_error(string, f(x)))).
user:file_search_path(below, left).
law(names(below(x), [relative_to('/tmp')], Ns), Ns, [['/left/x']]).
% Only a name that is atomic is a pattern, and the option alone says so.
law((member(F, ['r*/x', "*/x", '*'/x, either('*')]), names(F, [expand(true), solutions(all)], Ns)), Ns,
    [['/right/x'], ['/right/x'], ['/*/x'], ['/left/*', '/right/*']]).
law(names('no*', [expand(true)], Ns), Ns, [[]]).
law(names('r*', [expand(true), access(read)], _), x, raises(existence_error(source_sink, 'r*'))).
law(names('r*', [expand(true), access(read), file_errors(fail)], Ns), Ns, [[]]).
law(absolute_file_name(a, _, [expand(1)]), x, raises(type_error(boolean, 1))).
% In a directive a name starts from the directory of the file being loaded. A file that
% is not there may be in the working directory, unless a flag forbids it.
:- dynamic found/2.
told(File, Options) :-
    place(D),
    (   catch(absolute_file_name(File, P, [file_errors(fail)|Options]), error(E, _), P = E)
    ->  ( atom(P), atom_concat(D, N, P) -> true ; N = P )
    ;   N = none
    ),
    assertz(found(File, N)).
in_directive(Setting, Founds) :-
    retractall(found(_, _)), at('left/told.pl', Told), place(D), working_directory(Old, D),
    call_cleanup(( set_prolog_flag(source_search_working_directory, Setting), load_files(Told, []) ),
                 ( set_prolog_flag(source_search_working_directory, true), working_directory(_, Old) )),
    findall(F-N, found(F, N), Founds).
law((member(B, [true, false]), in_directive(B, Fs), member(F, Fs)), B-F,
    [true-(x-'/left/x'), true-(only-'/only'), true-(own-'/left/own'),
     false-(x-'/left/x'), false-(only-none), false-(own-'/left/own')]).
% It is told once that a file was found there.
:- dynamic told_of/1, user:message_hook/3.
:- multifile user:message_hook/3.
user:message_hook(deprecated(source_search_working_directory(File, _)), warning, _) :- assertz(told_of(File)).
user:message_hook(file_search(What, Path), informational, _) :-
    place(D), atom_concat(D, Name, Path), assertz(told_of(What-Name)).
law((in_directive(true, _), in_directive(true, _), told_of(File)), File, [only]).
% The flag verbose_file_search tells of each place where a file could be.
law((retractall(told_of(_)), setup_call_cleanup(set_prolog_flag(verbose_file_search, true),
         ( member(F, [x, z]), ignore(absolute_file_name(either(F), _, [access(read), file_errors(fail)])), fail ; true ),
         set_prolog_flag(verbose_file_search, false)),
     told_of(What-Name), What =.. [How, either(File), _]), How-File-Name,
    [tried-x-'/left/x', found-x-'/right/x', tried-z-'/left/z', tried-z-'/right/z']).
law(absolute_file_name(a, _, [access(foo)]), x, raises(domain_error(io_mode, foo))).
law(absolute_file_name(a, _, [file_type(1)]), x, raises(type_error(atom, 1))).
law(absolute_file_name(12, _, []), x, raises(type_error(string, 12))).

law(wildcard_match("*.pl", "foo.pl"), x, [x]).
law(wildcard_match("*.pl", "foo.plx"), x, []).
law(wildcard_match("[a-c]?.{pl,txt}", "b1.txt"), x, [x]).
law(wildcard_match("[a-c]?.{pl,txt}", "d1.txt"), x, []).
law(wildcard_match("FOO", "foo", [case_sensitive(false)]), x, [x]).
law(wildcard_match("\\*", "*"), x, [x]).
law(wildcard_match("[a", "a"), x, raises(syntax_error('Unmatched \'[\''))).
law(expand_file_name('{a,b}c', L), L, [[]]).
law((at('absent/*', P), expand_file_name(P, L)), L, [[]]).
law((put_file(leaf, a), at('leaf/*', P), expand_file_name(P, L)), L, [[]]).
law((length(Cs, 8192), maplist(=(0'a), Cs), atom_codes(A, Cs),
     atom_concat(A, '/*', P), expand_file_name(P, _)), x,
    raises(representation_error(max_path_length))).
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
law((exists_directory('/no/such/file')), x, []).
law((exists_file(12)), x, raises(type_error(string, 12))).
law((exists_file(_)), x, raises(instantiation_error)).
% A name that the system cannot take: it has a zero in it, or is too long.
law((exists_file('a\0\b')), x, raises(representation_error(nul_terminated_string('a\0\b')))).
law((length(L, 5000), maplist(=(0'a), L), exists_file(L)), x, raises(representation_error(max_path_length))).
law((length(L, 300), maplist(=(0'a), L), exists_file(L)), x, []).
law((length(L, 300), maplist(=(0'a), L), delete_file(L)), x, raises(representation_error(max_path_length))).
law((put_file(o1, a), at(o1, P), at(o2, Q), member(G, [size_file(Q, _), time_file(Q, _), delete_file(Q),
         rename_file(Q, P), delete_directory(Q), directory_files(Q, _), delete_directory(P),
         directory_files(P, _), make_directory(P)]),
     catch(G, error(E, _), true), E =.. [Kind, A|_], functor(G, N, _)), N-Kind-A,
    [size_file-existence_error-file, time_file-existence_error-file, delete_file-existence_error-file,
     rename_file-existence_error-file, delete_directory-existence_error-directory,
     directory_files-existence_error-file, delete_directory-existence_error-directory,
     directory_files-existence_error-directory, make_directory-existence_error-directory]).
law((at(o3, D), make_directory(D), put_file('o3/f', a), catch(delete_directory(D), error(E, _), true),
     E =.. [Kind|_]), Kind,
    [permission_error]).
law((put_file(o4, a), at(o4, P), catch(rename_file(P, P), error(E, _), true), E =.. [Kind, A, B|_]),
     Kind-A-B, [permission_error-rename-file]).
law((put_file(o5, a), at(o5, P), at(o7, L), link_file(o5, L, symbolic), read_link(L, To, Target),
     file_base_name(Target, B), (Target == P -> R = yes ; R = no)), To-B-R, [o5-o5-yes]).
law((put_file(o5, a), at(o5, P), read_link(P, _, _)), x, []).
law((at(loop, P), link_file(loop, P, symbolic), catch(size_file(P, _), error(E, _), true)), E,
    [representation_error(max_symbolic_links)]).
law((at(e4, P), make_directory(P), at('e4/loop', L), link_file(loop, L, symbolic), at('e4/dead', K),
     link_file(nowhere, K, symbolic), delete_directory_and_contents(P), \+ exists_directory(P)), x,
    [x]).
law((put_file(o8, a), at(o8, P), findall(M, (member(M, [read, write, append, execute, search, exist, none]),
     access_file(P, M)), Ms)), Ms, [[read, write, append, exist, none]]).
law((at(new, P), findall(M, (member(M, [read, write, append, exist, none]), access_file(P, M)), Ms)), Ms,
    [[write, append, none]]).
law(access_file(a, nosuch), x, raises(domain_error(io_mode, nosuch))).
law(access_file(f(x), 1), x, raises(type_error(atom, 1))).
law((put_file(o9, a), at(o9, P), same_file(P, P)), x, [x]).
law(same_file(nosuch, nosuch), x, [x]).
law((setenv(cetta_law, 'a b'), getenv(cetta_law, V), unsetenv(cetta_law),
     (getenv(cetta_law, _) -> R = set ; R = unset)), V-R, ['a b'-unset]).
law((setenv(cetta_law, 12), getenv(cetta_law, V)), V, ['12']).
law((member(G, [setenv('a=b', 1), unsetenv('')]), catch(G, error(E, _), true), callable(E),
     functor(E, N, _)), N, [system_error, system_error]).
law((working_directory(D, D), at(wd, P), make_directory(P), chdir(P), working_directory(W, D),
     file_base_name(W, B)), B, [wd]).
law((tmp_file(law, A), tmp_file(law, B), A \== B, is_absolute_file_name(A), \+ exists_file(A)), x, [x]).
law((tmp_file_stream(F, S, [extension(pl)]), write(S, "a. "), close(S), file_name_extension(_, E, F),
     size_file(F, N), delete_file(F)), E-N, [pl-3]).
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
law(coloured(predicate(iso), "x", [], T), T, ["\u001B[3;36mx\u001B[0m"]).
law(coloured(predicate(user), "x", [], T), T, ["\u001B[3;39mx\u001B[0m"]).
law(coloured(predicate(library(lists)), "x", [], T), T, ["\u001B[3;32mx\u001B[0m"]).
law(coloured([nosuch], "x", [], T), T, raises(domain_error(sgr_code, nosuch))).
law(coloured([fg(nosuch)], "x", [], T), T, raises(domain_error(sgr_code, fg(nosuch)))).
law(with_output_to(string(T), ansi_format([bold], "x", [])), T, ["x"]).

% Which error a goal about a file gives. With the flag fileerrors set to false, the
% system's refusal makes the goal fail, and a wrong argument is still an error.
in_place(Goal) :- place(D), working_directory(Old, D), call_cleanup(Goal, working_directory(_, Old)).
refused(Flag, Goal, R) :-
    current_prolog_flag(fileerrors, Old),
    setup_call_cleanup(set_prolog_flag(fileerrors, Flag),
                       in_place(catch(( Goal -> R = yes ; R = no ), error(R, _), true)),
                       set_prolog_flag(fileerrors, Old)).
:- put_file(plain, "text"), put_file(letters, "xyz"), at(full, P), make_directory(P), put_file('full/one', "1").
missing(rename_file(nosuch, x)).
missing(read_link(nosuch, _, _)).
missing(chmod(nosuch, +x)).
missing(set_time_file(nosuch, _, [])).
missing(set_time_file(nosuch, _, [modified(now)])).
missing(time_file(nosuch, _)).
missing(size_file(nosuch, _)).
missing(delete_file(nosuch)).
missing(delete_file(full)).
missing(delete_directory(nosuch)).
missing(delete_directory(plain)).
missing(delete_directory(full)).
missing(make_directory(full)).
missing(make_directory(plain)).
missing(make_directory('nosuch/x')).
missing(directory_files(nosuch, _)).
missing(chdir(nosuch)).
missing(working_directory(_, plain)).
missing(same_file(nosuch, nosuch2)).
missing(open(nosuch, read, _)).
missing(open('plain/x', read, _)).
missing(open(full, write, _)).
missing(open('nosuch/x', append, _)).
missing(see(nosuch)).
missing(tell('nosuch/x')).
missing(append('nosuch/x')).
missing(copy_file(nosuch, x)).
missing(consult(nosuch)).
missing(ensure_loaded(library(nosuch))).
missing(set_time_file(plain, _, [modified(a)])).
missing(open(_, read, _)).
missing(open(plain, foo, _)).
missing(delete_file(_)).
missing(size_file(_, _)).
missing(open('nul\000\x', read, _)).
missing(access_file(nosuch, foo)).
missing(read_term_from_atom('a b', _, [])).
law((missing(G), refused(true, G, R)), G-R,
    [rename_file(nosuch, x)-existence_error(file, nosuch), read_link(nosuch, _, _)-no,
     chmod(nosuch, +x)-existence_error(file, nosuch),
     set_time_file(nosuch, _, [])-existence_error(file, nosuch),
     set_time_file(nosuch, _, [modified(now)])-existence_error(file, nosuch),
     time_file(nosuch, _)-existence_error(file, nosuch),
     size_file(nosuch, _)-existence_error(file, nosuch),
     delete_file(nosuch)-existence_error(file, nosuch),
     delete_file(full)-permission_error(delete, file, full),
     delete_directory(nosuch)-existence_error(directory, nosuch),
     delete_directory(plain)-existence_error(directory, plain),
     delete_directory(full)-permission_error(delete, directory, full),
     make_directory(full)-existence_error(directory, full),
     make_directory(plain)-existence_error(directory, plain),
     make_directory('nosuch/x')-existence_error(directory, 'nosuch/x'),
     directory_files(nosuch, _)-existence_error(file, nosuch),
     chdir(nosuch)-existence_error(directory, nosuch),
     working_directory(_, plain)-existence_error(directory, plain), same_file(nosuch, nosuch2)-no,
     open(nosuch, read, _)-existence_error(source_sink, nosuch),
     open('plain/x', read, _)-existence_error(source_sink, 'plain/x'),
     open(full, write, _)-existence_error(source_sink, full),
     open('nosuch/x', append, _)-existence_error(source_sink, 'nosuch/x'),
     see(nosuch)-existence_error(source_sink, nosuch),
     tell('nosuch/x')-existence_error(source_sink, 'nosuch/x'),
     append('nosuch/x')-existence_error(source_sink, 'nosuch/x'),
     copy_file(nosuch, x)-existence_error(source_sink, nosuch),
     consult(nosuch)-existence_error(source_sink, nosuch),
     ensure_loaded(library(nosuch))-existence_error(source_sink, library(nosuch)),
     set_time_file(plain, _, [modified(a)])-type_error(time, a), open(_, read, _)-instantiation_error,
     open(plain, foo, _)-domain_error(io_mode, foo), delete_file(_)-instantiation_error,
     size_file(_, _)-instantiation_error,
     open('nul\0\x', read, _)-representation_error(nul_terminated_string('nul\0\x')),
     access_file(nosuch, foo)-domain_error(io_mode, foo),
     read_term_from_atom('a b', _, [])-syntax_error(operator_expected)]).
law((missing(G), refused(false, G, R)), G-R,
    [rename_file(nosuch, x)-no, read_link(nosuch, _, _)-no,
     chmod(nosuch, +x)-existence_error(file, nosuch),
     set_time_file(nosuch, _, [])-existence_error(file, nosuch),
     set_time_file(nosuch, _, [modified(now)])-existence_error(file, nosuch), time_file(nosuch, _)-no,
     size_file(nosuch, _)-no, delete_file(nosuch)-no, delete_file(full)-no, delete_directory(nosuch)-no,
     delete_directory(plain)-no, delete_directory(full)-no, make_directory(full)-no,
     make_directory(plain)-no, make_directory('nosuch/x')-no,
     directory_files(nosuch, _)-existence_error(file, nosuch), chdir(nosuch)-no,
     working_directory(_, plain)-no, same_file(nosuch, nosuch2)-no, open(nosuch, read, _)-no,
     open('plain/x', read, _)-no, open(full, write, _)-no, open('nosuch/x', append, _)-no,
     see(nosuch)-no, tell('nosuch/x')-no, append('nosuch/x')-no, copy_file(nosuch, x)-no,
     consult(nosuch)-existence_error(source_sink, nosuch),
     ensure_loaded(library(nosuch))-existence_error(source_sink, library(nosuch)),
     set_time_file(plain, _, [modified(a)])-type_error(time, a), open(_, read, _)-instantiation_error,
     open(plain, foo, _)-domain_error(io_mode, foo), delete_file(_)-instantiation_error,
     size_file(_, _)-instantiation_error,
     open('nul\0\x', read, _)-representation_error(nul_terminated_string('nul\0\x')),
     access_file(nosuch, foo)-domain_error(io_mode, foo),
     read_term_from_atom('a b', _, [])-syntax_error(operator_expected)]).

% The names that see/1, tell/1 and append/1 take.
law((member(P, [see, tell, append]), member(X, [[], "plain", plain, 1, 1.5, f(x), library(lists), [a],
     [0'a], _, user, a+b, "", '', '[]', full]), G =.. [P, X], refused(true, G, R), seen, told), G-R,
    [see([])-existence_error(source_sink, []), see("plain")-type_error(atom, "plain"), see(plain)-yes,
     see(1)-type_error(atom, 1), see(1.5)-type_error(atom, 1.5), see(f(x))-type_error(atom, f(x)),
     see(library(lists))-type_error(atom, library(lists)), see([a])-type_error(atom, [a]),
     see([97])-type_error(atom, [97]), see(_)-instantiation_error, see(user)-yes,
     see(a+b)-type_error(atom, a+b), see("")-type_error(atom, ""),
     see('')-existence_error(source_sink, ''), see('[]')-existence_error(source_sink, '[]'),
     see(full)-yes, tell([])-existence_error(source_sink, []), tell("plain")-type_error(atom, "plain"),
     tell(plain)-yes, tell(1)-type_error(atom, 1), tell(1.5)-type_error(atom, 1.5),
     tell(f(x))-type_error(atom, f(x)), tell(library(lists))-type_error(atom, library(lists)),
     tell([a])-type_error(atom, [a]), tell([97])-type_error(atom, [97]), tell(_)-instantiation_error,
     tell(user)-yes, tell(a+b)-type_error(atom, a+b), tell("")-type_error(atom, ""),
     tell('')-existence_error(source_sink, ''), tell('[]')-yes,
     tell(full)-existence_error(source_sink, full), append([])-existence_error(source_sink, []),
     append("plain")-type_error(atom, "plain"), append(plain)-yes, append(1)-type_error(atom, 1),
     append(1.5)-type_error(atom, 1.5), append(f(x))-type_error(atom, f(x)),
     append(library(lists))-type_error(atom, library(lists)), append([a])-type_error(atom, [a]),
     append([97])-type_error(atom, [97]), append(_)-instantiation_error, append(user)-yes,
     append(a+b)-type_error(atom, a+b), append("")-type_error(atom, ""),
     append('')-existence_error(source_sink, ''), append('[]')-yes,
     append(full)-existence_error(source_sink, full)]).
law((member(X, [[], [a], "", 1]), refused(true, open(X, read, _), R)), X-R,
    [[]-existence_error(source_sink, []), [a]-existence_error(source_sink, [a]),
     ""-existence_error(source_sink, ""), 1-type_error(string, 1)]).
% A file stays open until seen/0 or told/0 closes it: whoever comes back goes on.
law(in_place(( see(letters), get_char(A), see('full/one'), get_char(B), see(letters), get_char(C), seen,
    see(letters), get_char(D), seen, see('full/one'), get_char(E), seen )), [A, B, C, D, E],
    [[x, '1', y, x, end_of_file]]).
law((in_place(( tell(first), write(a), tell(second), write(b), tell(first), write(c), told,
     tell(second), write(d), told, append(first), write(e), told )), text_of(first, F),
     text_of(second, S)), F-S, ["ace"-"bd"]).
law((in_place(( see(plain), seeing(S), stream_property(S, file_name(N)), seen, tell(third), telling(T),
     stream_property(T, mode(M)), told )), seeing(S0), telling(T0), ( S0 == S -> A = same ; A = other ),
     ( T0 == T -> B = same ; B = other )), [N, M, A, B], [[plain, write, other, other]]).

:- initialization(( check_laws(files), place(D), delete_directory_and_contents(D), halt )).
