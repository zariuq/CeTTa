% How a program reads its command line: what argv_options/3 and argv_options/4 make of
% the arguments, what they say about a wrong one, the text about the options, and main/0.
:- use_module(laws).
:- use_module(library(main)).
:- multifile user:message_hook/3.
:- dynamic seen/1, watched/0.
:- discontiguous law/3.
% Some laws name this file.
:- prolog_load_context(directory, Folder), working_directory(_, Folder).

user:message_hook(debug_no_topic(_), _, _).
user:message_hook(Term, Kind, Lines) :-
    watched, Kind \== silent,
    with_output_to(string(Text), print_message_lines(current_output, '', Lines)),
    assertz(seen(Term-Text)).

% The answer or the error for each list of arguments: from the options that m declares,
% and without declarations.
given(Lists, Answers) :- given(m, [], Lists, Answers).
given(Module, Settings, Lists, Answers) :-
    findall(A, ( member(L, Lists), answer(argv_options(Module:L, P, O, Settings), P-O, A) ), Answers).
untyped(Lists, Answers) :-
    findall(A, ( member(L, Lists), answer(argv_options(nobody:L, P, O), P-O, A) ), Answers).
answer(Goal, Result, Answer) :-
    catch(( Goal -> Answer = Result ; Answer = no ), error(E, _), Answer = E).

% What a goal says, one text for each message.
said(Goal, Texts) :-
    retractall(seen(_)),
    setup_call_cleanup(assertz(watched), ignore(Goal), retractall(watched)),
    findall(T, retract(seen(_-T)), Texts).
says(Error, Text) :- said(print_message(error, error(opt_error(Error), _)), [Text]).
% The text about the options as lines, without the command, which every system calls by
% its own name.
usage(Module, Lines) :-
    said(argv_usage(Module:debug), [Text]),
    split_string(Text, "\n", "", All),
    findall(Line, ( member(L, All), without_command(L, Line) ), Lines).
without_command(Line, Short) :-
    (   sub_string(Line, 0, _, _, "Usage:"), once(sub_string(Line, _, _, After, "command_line.pl"))
    ->  sub_string(Line, _, After, 0, End), string_concat("Usage: ...", End, Short)
    ;   Short = Line
    ).

m:opt_type(verbose, verbose, boolean).
m:opt_type(v, verbose, boolean).
m:opt_type(quiet, quiet, boolean(true)).
m:opt_type(q, quiet, boolean(true)).
m:opt_type(loud, loud, boolean(false)).
m:opt_type(l, loud, boolean(false)).
m:opt_type(depth, depth, integer).
m:opt_type(d, depth, integer).
m:opt_type(count, count, nonneg).
m:opt_type(n, count, nonneg).
m:opt_type(times, times, natural).
m:opt_type(ratio, ratio, float).
m:opt_type(r, ratio, float).
m:opt_type(number, number, number).
m:opt_type(port, port, between(1, 65535)).
m:opt_type(p, port, between(1, 65535)).
m:opt_type(part, part, between(0.0, 1)).
m:opt_type(mode, mode, oneof([fast, slow])).
m:opt_type(m, mode, oneof([fast, slow])).
m:opt_type(name, name, atom).
m:opt_type(a, name, atom).
m:opt_type(title, title, string).
m:opt_type(term, term, term).
m:opt_type(named, named, term([variable_names(_)])).
m:opt_type(input, input, file(read)).
m:opt_type(file, file, file).
m:opt_type(make, make, file(create)).
m:opt_type(dir, dir, directory).
m:opt_type(from, from, directory(read)).
m:opt_type(into, into, directory(create)).
m:opt_type(cache, cache, (boolean|nonneg)).
m:opt_type(c, cache, (boolean|nonneg)).
m:opt_type(size, size, (integer|oneof([small, large]))).
m:opt_type(s, size, (integer|oneof([small, large]))).
m:opt_type(two_words, two_words, atom).
m:opt_type(items, items, list(integer)).
% Without declarations every --name is an option, and nothing else is.
law(untyped([[], [a], [a, '--verbose', b], ['--', '--a'], [a, '--', b, '--c', '--'],
    [-, '-a', '-abc', '-n5', '-5', '-a=1', '']], R), R,
    [[[]-[], [a]-[], [a, b]-[verbose(true)], ['--a']-[], [a, b, '--c', --]-[],
     [-, '-a', '-abc', '-n5', '-5', '-a=1', '']-[]]]).
law(untyped([['--no-color'], ['--nocolor'], ['--no-a-b'], ['--no-color=3'], ['--no-'], ['--no'],
    ['--no_a']], R), R,
    [[[]-[color(false)], []-[nocolor(true)], []-[a_b(false)], []-[no_color(3)], []-[''(false)],
     []-[no(true)], []-[no_a(true)]]]).
law(untyped([['--a-b', '--a_b', '--a-b=1'], ['--A=1', '--é=ü'], ['--1'], ['---x', '---']], R), R,
    [[[]-[a_b(true), a_b(true), a_b(1)], []-['A'(1), é(ü)], []-['1'(true)],
     []-['_x'(true), '_'(true)]]]).
law(untyped([['--n=3', '--n=1.5', '--n=1r3', '--n=0x10', '--n=-3', '--n=1e3'],
    ['--n=3x', '--n= 3', '--n=1+1'], ['--n='], ['--n=a=b', '--n==']], R), R,
    [[[]-[n(3), n(1.5), n(1r3), n(16), n(-3), n(1000.0)], []-[n('3x'), n(' 3'), n('1+1')], []-[n('')],
     []-[n('a=b'), n(=)]]]).
law(untyped([['--t=foo(X)', '--t=X', '--t="s"', '--t=a b', '--t=[1]', '--t=true']], R), R,
    [[[]-[t('foo(X)'), t('X'), t('"s"'), t('a b'), t('[1]'), t(true)]]]).
law(( argv_options(nobody:['--a=X', '--b=1', c], P, [A, B]), A = a(X), B = b(Y), atom(X),
     integer(Y) ), P-A-B, [[c]-a('X')-b(1)]).
law(untyped([foo, [a|b], [f(x)], [1], ["--s", '--a']], R), R,
    [[existence_error(matching_rule, prolog_main:argv_untyped_options(foo, _, _)),
     existence_error(matching_rule, prolog_main:argv_untyped_options(b, _, _)), type_error(atom, f(x)),
     [1]-[], []-[s(true), a(true)]]]).
law(argv_options(nobody:_, _, _), x,
    raises(existence_error(matching_rule, prolog_main:argv_untyped_options(_, _, _)))).
law(argv_options(nobody:[_], _, _), x, raises(instantiation_error)).
law(argv_options(nobody:['--a'|_], _, _), x,
    raises(existence_error(matching_rule, prolog_main:argv_untyped_options(_, _, _)))).
law(argv_options(nobody:[a, '--b'], [_], []), x, []).
law(argv_options(nobody:[a, '--b'], [_], [_]), x, [x]).
law(answer(argv_options(['--x=1', y], P, O), P-O, R), R, [[y]-[x(1)]]).

% Truth values, alone, with a value and negated.
law(given([['--verbose', '-v', '-vv'], ['--quiet', '-q'], ['--loud', '-l']], R), R,
    [[[]-[verbose(true), verbose(true), verbose(true), verbose(true)], []-[quiet(true), quiet(true)],
     []-[loud(false), loud(false)]]]).
law(given([['--no-verbose'], ['--noverbose'], ['--no_verbose'], ['--no-quiet'], ['--no-loud'],
    ['--noloud'], ['--no-v', '--nov']], R), R,
    [[[]-[verbose(false)], []-[verbose(false)], []-[verbose(false)], []-[quiet(false)], []-[loud(true)],
     []-[loud(true)], []-[verbose(false), verbose(false)]]]).
law(( member(W, [true, 'True', 'TRUE', on, 'On', 'ON', yes, 'Yes', 'YES', '1', false, 'False', 'FALSE',
     off, 'Off', 'OFF', no, 'No', 'NO', '0', t, tRUE, '', '2']), atom_concat('--verbose=', W, A),
     given([[A]], R) ), W-R,
    [true-[[]-[verbose(true)]], 'True'-[[]-[verbose(true)]], 'TRUE'-[[]-[verbose(true)]],
     on-[[]-[verbose(true)]], 'On'-[[]-[verbose(true)]],
     'ON'-[opt_error(value_type('verbose=ON', boolean, 'ON'))], yes-[[]-[verbose(true)]],
     'Yes'-[[]-[verbose(true)]], 'YES'-[opt_error(value_type('verbose=YES', boolean, 'YES'))],
     '1'-[[]-[verbose(true)]], false-[[]-[verbose(false)]], 'False'-[[]-[verbose(false)]],
     'FALSE'-[[]-[verbose(false)]], off-[[]-[verbose(false)]], 'Off'-[[]-[verbose(false)]],
     'OFF'-[opt_error(value_type('verbose=OFF', boolean, 'OFF'))], no-[[]-[verbose(false)]],
     'No'-[[]-[verbose(false)]], 'NO'-[opt_error(value_type('verbose=NO', boolean, 'NO'))],
     '0'-[[]-[verbose(false)]], t-[opt_error(value_type('verbose=t', boolean, t))],
     tRUE-[opt_error(value_type('verbose=tRUE', boolean, tRUE))],
     ''-[opt_error(value_type('verbose=', boolean, ''))],
     '2'-[opt_error(value_type('verbose=2', boolean, '2'))]]).
law(given([['--quiet=true', '--quiet=false'], ['--loud=true', '--loud=no'], ['--no-verbose=true'],
    ['-vtrue'], ['-v', true], ['--v']], R), R,
    [[[]-[quiet(true), quiet(false)], []-[loud(true), loud(false)],
     opt_error(unknown_option(m:'no-verbose')), opt_error(unknown_option(m:t)), [true]-[verbose(true)],
     []-[verbose(true)]]]).
law(given([['--no-depth'], ['--no-cache'], ['--nocache'], ['--no-size'], ['--no-none']], R), R,
    [[opt_error(unknown_option(m:no_depth)), []-[cache(false)], []-[cache(false)],
     opt_error(unknown_option(m:no_size)), opt_error(unknown_option(m:no_none))]]).

% A value stands behind =, in the next word or behind the letter.
law(given([['--depth=3'], ['--depth', '4'], ['-d5'], ['-d', '6'], ['-d', '-3'], ['-d-3'],
    ['--depth', '-3', a]], R), R,
    [[[]-[depth(3)], []-[depth(4)], []-[depth(5)], []-[depth(6)], []-[depth(-3)], []-[depth(-3)],
     [a]-[depth(-3)]]]).
law(given([['--depth=+3'], ['--depth=0x10'], ['--depth=1_000'], ['--depth= 5'], ['--depth=5 '],
    ['--depth=0\'a']], R), R,
    [[[]-[depth(3)], []-[depth(16)], []-[depth(1000)], opt_error(value_type('depth= 5', integer, ' 5')),
     opt_error(value_type('depth=5 ', integer, '5 ')), []-[depth(97)]]]).
law(given([['--depth=3.0'], ['--depth=x'], ['--depth='], ['-dx'], ['-d=7'], ['--depth'], ['-d']], R), R,
    [[opt_error(value_type('depth=3.0', integer, '3.0')), opt_error(value_type('depth=x', integer, x)),
     opt_error(value_type('depth=', integer, '')), opt_error(value_type(d, integer, x)),
     opt_error(value_type(d, integer, '=7')), opt_error(missing_value(depth, integer)),
     opt_error(missing_value(d, integer))]]).
law(given([['--depth', '--verbose'], ['-d', --], ['--depth', --, '3']], R), R,
    [[opt_error(value_type(depth, integer, '--verbose')), opt_error(value_type(d, integer, --)),
     opt_error(value_type(depth, integer, --))]]).
law(given([['--count=0', '-n5'], ['--count=-1'], ['-n-1'], ['--count=1.5'], ['--times=1'],
    ['--times=0'], ['--times=x']], R), R,
    [[[]-[count(0), count(5)], opt_error(value_type('count=-1', nonneg, '-1')),
     opt_error(value_type(n, nonneg, '-1')), opt_error(value_type('count=1.5', nonneg, '1.5')),
     []-[times(1)], opt_error(value_type('times=0', natural, '0')),
     opt_error(value_type('times=x', natural, x))]]).
law(given([['--ratio=1.5', '-r2', '-r', '1e3'], ['--ratio=1r4'], ['--ratio=x'],
    ['--number=3', '--number=1.5', '--number=1r3', '--number=0b101'], ['--number=x']], R), R,
    [[[]-[ratio(1.5), ratio(2.0), ratio(1000.0)], []-[ratio(0.25)],
     opt_error(value_type('ratio=x', float, x)), []-[number(3), number(1.5), number(1r3), number(5)],
     opt_error(value_type('number=x', number, x))]]).
law(given([['--port=1', '--port=65535', '-p80'], ['--port=0'], ['-p', '65536'], ['--port=5.0'],
    ['--part=1', '--part=0', '--part=0.5'], ['--part=1.5']], R), R,
    [[[]-[port(1), port(65535), port(80)], opt_error(value_type('port=0', between(1, 65535), '0')),
     opt_error(value_type(p, between(1, 65535), '65536')),
     opt_error(value_type('port=5.0', between(1, 65535), '5.0')), []-[part(1.0), part(0.0), part(0.5)],
     opt_error(value_type('part=1.5', between(0.0, 1), '1.5'))]]).
law(given([['--mode=fast', '-mslow', '-m', fast], ['--mode=medium'], ['--mode=f'], ['--mode='],
    ['-mmedium']], R), R,
    [[[]-[mode(fast), mode(slow), mode(fast)],
     opt_error(value_type('mode=medium', oneof([fast, slow]), medium)),
     opt_error(value_type('mode=f', oneof([fast, slow]), f)),
     opt_error(value_type('mode=', oneof([fast, slow]), '')),
     opt_error(value_type(m, oneof([fast, slow]), medium))]]).
law(given([['--name=x', '--name=3', '--name=', '-ay', '-a', z, '-a=3', '--name=a=b', '--name=a b'],
    ['--title=x', '--title=3', '--title=']], R), R,
    [[[]-[name(x), name('3'), name(''), name(y), name(z), name('=3'), name('a=b'), name('a b')],
     []-[title("x"), title("3"), title("")]]]).
law(( argv_options(m:['--name=3', '--title=3'], [], [name(A), title(S)], []), atom(A), string(S) ), A-S,
    ['3'-"3"]).
law(given([['--two-words=x'], ['--two_words=x'], ['--two-words', x], ['-two']], R), R,
    [[[]-[two_words(x)], []-[two_words(x)], []-[two_words(x)], opt_error(unknown_option(m:t))]]).

% Terms, files and directories.
law(given([['--term=f(X, Y, X)'], ['--term=1+2'], ['--term= a. '], ['--term='], ['--named=g(X, Y)'],
    ['--named=a']], R), R,
    [[[]-[term(f(A, _, A))], []-[term(1+2)], []-[term(a)], []-[term(end_of_file)],
     []-[named(g(B, C)-['X'=B, 'Y'=C])], []-[named(a-[])]]]).
law(given([['--term=f('], ['--term=a b']], [E1, E2]), E1-E2,
    [syntax_error(end_of_clause)-syntax_error(operator_expected)]).
law(given([['--file=/no/such/file'], ['--file='], ['--file=a b'], ['--input=command_line.pl'],
    ['--input=-'], ['--input=/no/such/file']], R), R,
    [[[]-[file('/no/such/file')], []-[file('')], []-[file('a b')], []-[input('command_line.pl')],
     []-[input(-)], opt_error(access_file('/no/such/file', read))]]).
law(given([['--make=x']], R), R, [[domain_error(io_mode, create)]]).
law(given([['--dir=/no/such'], ['--dir=.'], ['--from=.'], ['--from=/no/such'],
    ['--from=command_line.pl'], ['--into=.'], ['--into=./new_one'], ['--into=/no/such/one'],
    ['--into=command_line.pl']], R), R,
    [[[]-[dir('/no/such')], []-[dir('.')], []-[from('.')],
     opt_error(value_type('from=/no/such', directory(read), '/no/such')),
     opt_error(value_type('from=command_line.pl', directory(read), 'command_line.pl')), []-[into('.')],
     []-[into('./new_one')],
     opt_error(value_type('into=/no/such/one', directory(create), '/no/such/one')),
     opt_error(value_type('into=command_line.pl', directory(create), 'command_line.pl'))]]).

% With several types the first one that takes the value decides. If one of them is a
% truth value, the option may stand alone.
law(given([['--cache'], ['-c'], ['--cache=5'], ['--cache=1'], ['--cache=no'], ['--cache=-1'],
    ['--cache', '5'], ['-c5'], ['-c', '5'], ['-c', x]], R), R,
    [[[]-[cache(true)], opt_error(missing_value(c, (boolean| nonneg))), []-[cache(5)], []-[cache(true)],
     []-[cache(false)], opt_error(value_type('cache=-1', (boolean| nonneg), '-1')), ['5']-[cache(true)],
     []-[cache(5)], []-[cache(5)], opt_error(value_type(c, (boolean| nonneg), x))]]).
law(given([['--size=3', '--size=small'], ['-s3', '-slarge', '-s', small], ['--size=x'], ['--size'],
    ['-s']], R), R,
    [[[]-[size(3), size(small)], []-[size(3), size(large), size(small)],
     opt_error(value_type('size=x', (integer| oneof([small, large])), x)),
     opt_error(missing_value(size, (integer| oneof([small, large])))),
     opt_error(missing_value(s, (integer| oneof([small, large]))))]]).
law(given([['--items=[1]'], ['--items=1'], ['--items']], R), R,
    [[opt_error(value_type('items=[1]', list(integer), '[1]')),
     opt_error(value_type('items=1', list(integer), '1')),
     opt_error(missing_value(items, list(integer)))]]).

% Letters together
law(given([['-vq'], ['-vd3'], ['-vd', '4'], ['-vqd5', a], ['-dv'], ['-d3v'], ['-vx'], ['-xv'], ['-x'],
    ['-verbose']], R), R,
    [[[]-[verbose(true), quiet(true)], []-[verbose(true), depth(3)], []-[verbose(true), depth(4)],
     [a]-[verbose(true), quiet(true), depth(5)], opt_error(value_type(d, integer, v)),
     opt_error(value_type(d, integer, '3v')), opt_error(unknown_option(m:x)),
     opt_error(unknown_option(m:x)), opt_error(unknown_option(m:x)), opt_error(unknown_option(m:e))]]).
% Unknown options are an error, or they are passed on. Arguments may end the options.
law(given([['-x'], ['--x'], ['--x-y'], ['--x-y=3'], ['--x=3'], [a, -, '--', '--x', '-x']], R), R,
    [[opt_error(unknown_option(m:x)), opt_error(unknown_option(m:x)), opt_error(unknown_option(m:x_y)),
     opt_error(unknown_option(m:'x-y')), opt_error(unknown_option(m:x)), [a, -, '--x', '-x']-[]]]).
law(given(m, [unknown_option(pass)], [['-x', '--x', '--x-y', '--x-y=3', a], ['-vxqz', b], ['-xd', '3'],
    ['-dx'], ['--none', '--depth=x']], R), R,
    [[['-x', '--x', '--x_y', '--x-y=3', a]-[], ['-xz', b]-[verbose(true), quiet(true)],
     ['-x']-[depth(3)], opt_error(value_type(d, integer, x)),
     opt_error(value_type('depth=x', integer, x))]]).
law(given(m, [unknown_option(error)], [['-x']], R), R, [[opt_error(unknown_option(m:x))]]).
law(given(m, [options_after_arguments(false)], [['-v', a, '-q'], [a, '--depth', '3'],
    ['--depth', '3', a, b], ['-v', '--', '-q'], [-, '-v'], []], R), R,
    [[[a, '-q']-[verbose(true)], [a, '--depth', '3']-[], [a, b]-[depth(3)], ['-q']-[verbose(true)],
     [-, '-v']-[], []-[]]]).
law(given(m, [options_after_arguments(true)], [['-v', a, '-q']], R), R,
    [[[a]-[verbose(true), quiet(true)]]]).
law(given(m, [options_after_arguments(false), unknown_option(pass)],
    [['-x', '-v'], ['-v', '-x', '-v', a, '-v']], R), R,
    [[['-x']-[verbose(true)], ['-x', a, '-v']-[verbose(true), verbose(true)]]]).
law(given(m, [on_error(print_message(error))], [['-x']], R), R, [[opt_error(unknown_option(m:x))]]).
law(given(nobody, [], [['--a'], ['-a'], [a, '--', '--a']], R), R,
    [[opt_error(unknown_option(nobody:a)), opt_error(unknown_option(nobody:a)), [a, '--a']-[]]]).
law(answer(argv_options(m:['-v', '--depth=3', a], P, O), P-O, R), R, [[a]-[verbose(true), depth(3)]]).
law(argv_options(m:['-v'], P, [verbose(false)], []), P, []).

% What is said about an argument that is wrong
law(says(unknown_option(m:x), T), T, ["Unknown option: -x (-h for help)\n"]).
law(says(unknown_option(m:some_name), T), T, ["Unknown option: --some_name (-h for help)\n"]).
law(says(unknown_option(helps:x), T), T, ["Unknown option: -x (--help for help)\n"]).
law(says(unknown_option(explains:x), T), T, ["Unknown option: -x (-? for help)\n"]).
law(says(missing_value(d, integer), T), T, ["Option -d requires an argument (of type integer)\n"]).
law(says(missing_value(depth, (integer|oneof([a, b]))), T), T,
    ["Option --depth requires an argument (of type integer|oneof([a,b]))\n"]).
law(( member(Type, [integer, nonneg, natural, float, boolean, between(1, 5), oneof([a]),
     oneof([a, b, c]), (nonneg|oneof([none])), directory(read), list(atom)]),
     says(value_type('n=x', Type, x), T) ), T,
    ["Option --n=x requires an argument of type integer (found x)\n",
     "Option --n=x requires a non-negative integer (found x)\n",
     "Option --n=x requires a positive integer (>= 1) (found x)\n",
     "Option --n=x requires an argument of type float (found x)\n",
     "Option --n=x requires an argument of type boolean (found x)\n",
     "Option --n=x requires a number 1..5 (found x)\n", "Option --n=x requires a (found x)\n",
     "Option --n=x requires one of a, b, c (found x)\n",
     "Option --n=x requires a non-negative integer or none (found x)\n",
     "Option --n=x requires an argument of type directory(read) (found x)\n",
     "Option --n=x requires an argument of type list(atom) (found x)\n"]).
law(says(value_type(n, integer, 'a b'), T), T,
    ["Option -n requires an argument of type integer (found a b)\n"]).
law(( member(Access, [read, write, append, execute, exist]),
     says(access_file('some file', Access), T) ), T,
    ["Cannot access file some file for reading\n", "Cannot access file some file for writing\n",
     "Cannot access file some file for writing\n", "Cannot access file some file for executing\n",
     "File some file does not exist\n"]).

helps:opt_type(help, help, boolean).
helps:opt_type(h, host, atom).
helps:opt_type(host, host, atom).
helps:opt_help(help(header), "Copies a file.").
helps:opt_help(help(usage), " [option ...] from to").
helps:opt_help(help(footer), ["Two ", 'lines ~w'-[at], nl, "the end"]).
helps:opt_help(help, "This text").
helps:opt_help(host, "Where the file is").
explains:opt_type('?', help, boolean).
explains:opt_type(explain, help, boolean).
explains:opt_type(name, name, atom).
explains:opt_help(help(header), ["Text of ", \bold(explains)]).
explains:opt_help(name, ["one line", "another line"]).
explains:bold(X) --> [ 'the ~w'-[X] ].
silent:opt_type(a, a, boolean).

% The text about the options
law(usage(m, L), L,
    [["Usage: ... [options]", "", "Options:",
     "-h, -?, --help                 Show this help message and exit",
     "-v, --verbose                  ", "-q, --quiet                    ",
     "-l, --loud                     ", "-d INTEGER, --depth=INTEGER    ",
     "-n NONNEG, --count=NONNEG      ", "--times=NATURAL                ",
     "-r FLOAT, --ratio=FLOAT        ", "--number=NUMBER                ",
     "-p BETWEEN, --port=BETWEEN     ", "--part=BETWEEN                 ",
     "-m {fast,slow}, --mode={fast,slow}", "                               ",
     "-a ATOM, --name=ATOM           ", "--title=STRING                 ",
     "--term=TERM                    ", "--named=TERM                   ",
     "--input=FILE                   ", "--file=FILE                    ",
     "--make=FILE                    ", "--dir=DIRECTORY                ",
     "--from=DIRECTORY               ", "--into=DIRECTORY               ",
     "-c [|], --cache[=|]            ", "-s |, --size=|                 ",
     "--two_words=ATOM               ", "--items=LIST                   ", ""]]).
law(usage(helps, L), L,
    [["Copies a file.", "", "Usage: ... [option ...] from to", "", "Options:",
     "--help               This text", "-h ATOM, --host=ATOM Where the file is", "", "Two lines at",
     "the end", ""]]).
law(usage(explains, L), L,
    [["Text of the explains", "", "Usage: ... [options]", "", "Options:", "-?, --explain ",
     "--name=ATOM   one line", "              another line", ""]]).
law(usage(silent, L), L,
    [["Usage: ... [options]", "", "Options:", "-h, -?, --help Show this help message and exit",
     "-a             ", ""]]).
law(usage(nobody, L), L,
    [["Usage: ... [options]", "", "Options:", "-h, -?, --help Show this help message and exit", ""]]).

% The flags stand in one column, up to thirty characters wide, and a text that does not
% fit beside them is filled.
law(( texts([a-"short", 'twenty-five-letters-long'-"beside it",
     'an-option-that-is-more-than-thirty-letters-long'-"below it"], L) ), L,
    [["Usage: ... [options]", "", "Options:",
     "-h, -?, --help                 Show this help message and exit",
     "-a                             short", "--twenty-five-letters-long     beside it",
     "--an-option-that-is-more-than-thirty-letters-long", "                               below it",
     ""]]).
law(( texts([a-"This text is longer than what is left of a line of eighty characters.",
     b-"This text  has two blanks and\na line end."], L) ), L,
    [["Usage: ... [options]", "", "Options:", "-h, -?, --help Show this help message and exit",
     "-a             This text is longer than what is left of a line of eighty",
     "               characters.", "-b             This text  has two blanks and", "a line end.", ""]]).
law(( texts([a-['A line of a list stays as it is, even if there is no room for all of it.', "  two"],
     b-["alone"], c-"last"], L) ), L,
    [["Usage: ... [options]", "", "Options:", "-h, -?, --help Show this help message and exit",
     "-a             A line of a list stays as it is, even if there is no room for all of it.",
     "                 two", "-b             alone", "", "-c             last", ""]]).

:- dynamic made:opt_type/3, made:opt_help/2, made:opt_meta/2.
texts(Options, Lines) :-
    retractall(made:opt_type(_, _, _)), retractall(made:opt_help(_, _)),
    forall(member(Name-Text, Options),
           ( assertz(made:opt_type(Name, Name, boolean)), assertz(made:opt_help(Name, Text)) )),
    usage(made, Lines).
% The place of the value of a flag, from its type or from opt_meta/2
places(Options, Lines) :-
    retractall(made:opt_type(_, _, _)), retractall(made:opt_help(_, _)),
    retractall(made:opt_meta(_, _)),
    forall(member(o(Flag, Name, Type), Options), assertz(made:opt_type(Flag, Name, Type))),
    assertz(made:opt_meta(port, 'PORT')), assertz(made:opt_meta(level, 'N')),
    usage(made, [_, _, _, _|Lines]).

law(places([o(a, a, boolean), o(b, b, boolean(true)), o(i, i, integer), o(int, i, integer),
    o(f, f, file(read)), o(m, m, oneof([x, y])), o(p, port, between(1, 9)),
    o(port, port, between(1, 9))], L), L,
    [["-a                        ", "-b                        ", "-i INTEGER, --int=INTEGER ",
     "-f FILE                   ", "-m {x,y}                  ", "-p PORT, --port=PORT      ", ""]]).
law(places([o(level, level, (boolean|integer)), o(l, level, (boolean|integer)), o(x, x, (integer|atom)),
    o(ex, x, (integer|atom)), o(o, o, (boolean|atom)), o(oh, o, (boolean|atom))], L), L,
    [["-l [N], --level[=N] ", "-x |, --ex=|        ", "-o [|], --oh[=|]    ", ""]]).

% Options that a program may add to its own
law(( cli_debug_opt_type(F, N, T) ), F-N-T,
    [debug-debug-string, spy-spy-string, gspy-gspy-string, interactive-interactive-boolean]).
law(( cli_debug_opt_meta(N, M) ), N-M, [debug-'TOPICS', spy-'PREDICATES', gspy-'PREDICATES']).
law(( forall(cli_debug_opt_type(_, N, _), cli_debug_opt_help(N, _)) ), x, [x]).
law(cli_parse_debug_options([a(1), b, verbose(true), interactive(false)], R), R,
    [[a(1), b, verbose(true), interactive(false)]]).
law(( nodebug(one), nodebug(two(_)), cli_parse_debug_options([a, debug("one;two(X)"), b], R),
     findall(T, ( member(T, [one, two(_)]), debugging(T, true) ), L), nodebug(one),
     nodebug(two(_)) ), R-L, [[a, b]-[one, two(_)]]).
law(cli_parse_debug_options([], R), R, [[]]).

% main/0 hands the arguments to main/1. Its answers, its failure and its errors are
% those of main/1.
:- dynamic kept/2.
main([many]) :- !, member(X, [1, 2]), assertz(kept(many, X)).
main([no]) :- !, fail.
main([wrong]) :- !, X is foo + 1, print(X).
main(Arguments) :- assertz(kept(arguments, Arguments)).
with_arguments(Arguments, Goal) :-
    current_prolog_flag(argv, Old), on_signal(int, Before, Before),
    setup_call_cleanup(set_prolog_flag(argv, Arguments), Goal,
                       ( set_prolog_flag(argv, Old), on_signal(int, _, Before) )).
runs(Arguments, Count, Kept, Handler) :-
    retractall(kept(_, _)),
    with_arguments(Arguments, ( aggregate_all(count, main, Count), on_signal(int, Handler, Handler) )),
    findall(K-V, kept(K, V), Kept).

law(runs([a, '--b=c', --, '-d'], C, K, _), C-K, [1-[arguments-[a, '--b=c', --, '-d']]]).
law(runs([], C, K, _), C-K, [1-[arguments-[]]]).
law(runs([many], C, K, _), C-K, [2-[many-1, many-2]]).
law(runs([no], C, K, _), C-K, [0-[]]).
law(with_arguments([wrong], main), x, raises(type_error(evaluable, foo/0))).
law(runs([a], _, _, H), H, [prolog_main:interrupt]).
law(( current_prolog_flag(toplevel_goal, Old), on_signal(int, H, H), cli_enable_development_system,
     current_prolog_flag(toplevel_goal, G), on_signal(int, I, H),
     set_prolog_flag(toplevel_goal, Old) ), G-I, [prolog-debug]).

% Tools that look for the callers of a predicate learn what is called without being written there.
law(prolog:called_by(main, L), L, [[main(_)]]).
law(prolog:called_by(argv_options(m:_, _, _), L), L,
    [[opt_type(_, _, _), opt_help(_, _), opt_meta(_, _)]]).
law(prolog:called_by(argv_options(_, _, _, _), L), L,
    [[opt_type(_, _, _), opt_help(_, _), opt_meta(_, _)]]).
law(( member(G, [argv_usage(_), cli_enable_development_system, cli_parse_debug_options(_, _)]),
     prolog:called_by(G, _) ), G, []).

:- initialization(( check_laws(command_line), halt )).
