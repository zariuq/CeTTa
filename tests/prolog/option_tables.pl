:- use_module(laws).
:- use_module(library(optparse)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Options on a command line, read by a table, and the text of help that is made from it. */
table([
    [opt(mode), type(atom), default('SCAN'), shortflags([m]), longflags([mode]),
     help(['what is done, one of', '  SCAN: read all', '  MAKE: write numbers'])],
    [opt(cache), type(boolean), default(true), shortflags([r]), longflags(['rebuild-cache']),
     help('build the cache again')],
    [opt(limit), type(float), default(0.1), shortflags([t, h]), longflags(['heat-limit'])],
    [opt(depth), meta('K'), type(integer), default(3), shortflags([i, d]), longflags([depths, iters]),
     help("stop after K steps")],
    [opt(term), default([1, 2]), longflags([term]), help('a term')],
    [opt(file), meta('FILE'), type(atom), shortflags([o]), longflags(['output-file'])],
    [opt(path), default('/some/path')]]).

/* parsed(+Table, +Arguments, +How, -Result): an error E is said(E) if something is said about it. */
parsed(Table, Arguments, How, Result) :-
    with_output_to(string(Said),
        catch(opt_parse(Table, Arguments, Options, Rest, How), error(E, _), true)),
    ( var(E) -> Result = Options-Rest ; Said == "" -> Result = E ; Result = said(E) ).
/* given(+Arguments, -Result): only the options that are not as the table says. */
given(Arguments, Result) :-
    table(Table), parsed(Table, Arguments, [], Result0),
    (   Result0 = Options-Rest
    ->  parsed(Table, [], [], Plain-_), changed(Options, Plain, Changed), Result = Changed-Rest
    ;   Result = Result0
    ).
changed([], _, []).
changed([O|Os], Plain, Changed) :-
    ( member(P, Plain), O =@= P -> Changed = Changed1 ; Changed = [O|Changed1] ),
    changed(Os, Plain, Changed1).
one(Arguments, Type, Result) :- parsed([[opt(x), type(Type), shortflags([x])]], Arguments, [], Result).

/* Values follow their flags or stand in the same argument. */
law(( table(T), opt_parse(T, ['-d5', '--heat-limit', '0.14', '--term=[1,1,2]', '--iters', '7',
     '-oout.txt', '--rebuild-cache', false, 'in.txt'], Os, Ps) ), Os-Ps,
    [[mode('SCAN'), path('/some/path'), limit(0.14), term([1, 1, 2]), depth(7), file('out.txt'),
     cache(false)]-['in.txt']]).
law(( table(T), opt_parse(T, [], Os, Ps) ), Os-Ps,
    [[mode('SCAN'), cache(true), limit(0.1), depth(3), term([1, 2]), file(_), path('/some/path')]-[]]).
law(( member(As, [[a, '-d', '5', b], ['-d5'], ['--d', '5'], ['--d=5'], ['--depths=5'],
     ['--depths', '5'], ['--iters=5'], ['-d', '-3'], ['-d-3'], ['-i', '1', '-d', '2'], ['-o', '-d'],
     ['-o'], ['--output-file='], ['--output-file=a=b'], ['-o a'], ['-m', '--', x]]),
     given(As, R) ), As-R,
    [[a, '-d', '5', b]-([depth(5)]-[a, b]), ['-d5']-([depth(5)]-[]), ['--d', '5']-([depth(5)]-[]),
     ['--d=5']-([depth(5)]-[]), ['--depths=5']-([depth(5)]-[]), ['--depths', '5']-([depth(5)]-[]),
     ['--iters=5']-([depth(5)]-[]), ['-d', '-3']-([depth(-3)]-[]), ['-d-3']-([depth(-3)]-[]),
     ['-i', '1', '-d', '2']-([depth(2)]-[]), ['-o', '-d']-([file('-d')]-[]), ['-o']-([file('')]-[]),
     ['--output-file=']-([file('')]-[]), ['--output-file=a=b']-([file('a=b')]-[]),
     ['-o a']-([file(' a')]-[]), ['-m', --, x]-([mode(--)]-[x])]).
law(( member(As, [['-r'], ['-r', false], ['-r', true, false], ['-r', x], ['-rfalse'], ['--r'],
     ['--rebuild-cache=false'], ['--no-rebuild-cache'], ['--no-r', true],
     ['--no-rebuild-cache', '-r']]), given(As, R) ), As-R,
    [['-r']-([]-[]), ['-r', false]-([cache(false)]-[]), ['-r', true, false]-([]-[false]),
     ['-r', x]-([]-[x]), ['-rfalse']-([cache(false)]-[]), ['--r']-([]-[]),
     ['--rebuild-cache=false']-([cache(false)]-[]), ['--no-rebuild-cache']-([cache(false)]-[]),
     ['--no-r', true]-([cache(false)]-[true]), ['--no-rebuild-cache', '-r']-([]-[])]).
/* A flag has a letter first, then letters, - and _. What does not begin like one belongs to none. */
law(( member(A, ['-', '--', '---', '-1', '-_', '- d', '--1', '--depths5', '--de.p', '--=x', '--a b', '',
     'd=5']), given([A], R) ), A-R,
    [(-)-([]-[-]), -- - ([]-[--]), --- - ([]-[---]), '-1'-([]-['-1']), '-_'-([]-['-_']),
     '- d'-([]-['- d']), '--1'-([]-['--1']), '--depths5'-([]-['--depths5']), '--de.p'-([]-['--de.p']),
     '--=x'-([]-['--=x']), '--a b'-([]-['--a b']), ''-([]-['']), 'd=5'-([]-['d=5'])]).
law(( member(A, ['-q', '--quiet', '--quiet=1', '--no-depths', '--no-quiet', '--no-', '--depths-', '-dx',
     '-d=5', '-q=5', '-t1', '--rebuild-cache=no', '--rebuild-cache=', '--term=f(']),
     given([A], R) ), A-R,
    ['-q'-existence_error(commandline_option, q), '--quiet'-existence_error(commandline_option, quiet),
     '--quiet=1'-existence_error(commandline_option, quiet),
     '--no-depths'-existence_error(commandline_option, 'no-depths'),
     '--no-quiet'-existence_error(commandline_option, 'no-quiet'),
     '--no-'-existence_error(commandline_option, 'no-'),
     '--depths-'-existence_error(commandline_option, 'depths-'),
     '-dx'-said(syntax_error(illegal_number)), '-d=5'-syntax_error('disallowed: <shortflag>=<value>'),
     '-q=5'-syntax_error('disallowed: <shortflag>=<value>'), '-t1'-said(type_error(flag_value, float)),
     '--rebuild-cache=no'-said(type_error(flag_value, boolean)),
     '--rebuild-cache='-said(type_error(flag_value, boolean)),
     '--term=f('-said(syntax_error(end_of_clause))]).
law(( member(As, [['-dx', '-q'], ['-q', '-dx'], ['-d']]), given(As, R) ), As-R,
    [['-dx', '-q']-said(syntax_error(illegal_number)),
     ['-q', '-dx']-existence_error(commandline_option, q), ['-d']-said(syntax_error(illegal_number))]).

/* A value that cannot be read is told before the error. */
law(( member(G-T, ['-dx'-integer, '--rebuild-cache=no'-boolean, '--term='-term]), table(Table),
     with_output_to(string(S), catch(opt_parse(Table, [G], _, _), error(_, _), true)) ), T-S,
    [integer-"\nERROR: flag 'd': expected atom parsable as integer, found 'x' \n",
     boolean-"\nERROR: flag 'rebuild-cache': expected atom parsable as boolean, found 'no' \n",
     term-"\nERROR: flag 'term': expected atom parsable as term, found '' \n"]).

/* The types. */
law(( member(A, ['-x5', '-x 5', '-x+5', '-x0x1F', '-x1_000', '-x5.0', '-x5r3', '-x']),
     one([A], integer, R) ), A-R,
    ['-x5'-([x(5)]-[]), '-x 5'-([x(5)]-[]), '-x+5'-([x(5)]-[]), '-x0x1F'-([x(31)]-[]),
     '-x1_000'-([x(1000)]-[]), '-x5.0'-said(type_error(flag_value, integer)),
     '-x5r3'-said(type_error(flag_value, integer)), '-x'-said(syntax_error(illegal_number))]).
law(( member(A, ['-x1.5', '-x-0.5', '-x1e3', '-x5', '-x.5']), one([A], float, R) ), A-R,
    ['-x1.5'-([x(1.5)]-[]), '-x-0.5'-([x(-0.5)]-[]), '-x1e3'-([x(1000.0)]-[]),
     '-x5'-said(type_error(flag_value, float)), '-x.5'-said(syntax_error(illegal_number))]).
law(( member(A, ['-xf(Y, Z, Y)', '-xf(a).', '-xX', '-x"s"', '-x[a|b]', '-xa b', '-x']),
     one([A], term, R) ), A-R,
    ['-xf(Y, Z, Y)'-([x(f(A, _, A))]-[]), '-xf(a).'-([x(f(a))]-[]), '-xX'-([x(_)]-[]),
     '-x"s"'-([x("s")]-[]), '-x[a|b]'-([x([a|b])]-[]), '-xa b'-said(syntax_error(operator_expected)),
     '-x'-said(syntax_error(end_of_string))]).
law(( member(A, ['-xf(Y)', '-x''a''', '-x 1', '-x']), one([A], atom, R) ), A-R,
    ['-xf(Y)'-([x('f(Y)')]-[]), '-x\'a\''-([x('\'a\'')]-[]), '-x 1'-([x(' 1')]-[]), '-x'-([x('')]-[])]).
law(( member(T, [number, string, oneof([a, b]), list, no_such_type]), one(['-xa'], T, R) ), T-R,
    [number-said(type_error(flag_value, number)), string-said(type_error(flag_value, string)),
     oneof([a, b])-said(type_error(flag_value, oneof([a, b]))), list-said(type_error(flag_value, list)),
     no_such_type-existence_error(type, no_such_type)]).
:- multifile optparse:parse_type/3, error:has_type/2.
error:has_type(colour, X) :- nonvar(X), memberchk(X, [red, green]).
optparse:parse_type(colour, Codes, Colour) :-
    atom_codes(C, Codes), member(C-Colour, [r-red, r-green, g-green]).
optparse:parse_type(colour, `!`, _) :- throw(error(oops, _)).
law(( member(A, ['-xr', '-xg', '-xb', '-x!']), one([A], colour, R) ), A-R,
    ['-xr'-([x(red)]-[]), '-xg'-([x(green)]-[]), '-xb'-said(type_error(flag_value, colour)),
     '-x!'-said(oops)]).
law(( member(D, [red, blue]), parsed([[opt(x), type(colour), default(D)]], [], [], R) ), R,
    [[x(red)]-[], type_error(colour, blue)]).

/* What is wrong in a table is found before anything is read. */
law(( member(T, [_, [[opt(a)|_]], [[opt(a), default(_)]], [foo], [[]], [[type(atom)]],
     [[opt(a), opt(b)]], [[opt(a), type(atom), type(atom)]], [[opt(a), other(1)]],
     [[opt(a), type(other)]], [[opt(a), type(integer), default(x)]],
     [[opt(a), type(float), default(1)]], [[opt(a), shortflags([ab])]],
     [[opt(a), shortflags([x])], [opt(b), longflags([x])]],
     [[opt(a), default(1)], [opt(a), default(2)]], [[opt(1)]]]), parsed(T, ['-x'], [], R) ), R,
    [instantiation_error, instantiation_error, instantiation_error, type_error(list, foo),
     domain_error(unique_atom, []), domain_error(unique_atom, [type(atom)]),
     domain_error(unique_functor, _), domain_error(unique_functor, _), domain_error(opt_spec, other),
     existence_error(type, other), type_error(integer, x), type_error(float, 1),
     domain_error(short_flag, ab), domain_error(unique_atom, x), domain_error(unique_atom, a),
     existence_error(commandline_option, x)]).
law(( member(T-As, [[[opt(a)], [opt(a)]]-[], [[opt(a), type(integer), default('_')]]-[],
     [[opt(a), shortflags([x, x]), longflags([x])]]-['-x1'], []-[a, b], [[opt(a), shortflags(x)]]-[]]),
     parsed(T, As, [], R) ), R, [[a(_)]-[], [a(_)]-[], [a(1)]-[], []-[a, b], [a(_)]-[]]).
law(( member(T, [[[opt(a), other(1)], [opt(b)], [type(atom)]],
     [[type(atom)], [opt(a), shortflags([ab])]], [[opt(a), type(other)], [opt(b), shortflags([ab])]],
     [[opt(b), shortflags([ab])], [opt(a), type(other)]]]), parsed(T, [], [], R) ), R,
    [domain_error(opt_spec, other), domain_error(unique_atom, [type(atom)]),
     existence_error(type, other), domain_error(short_flag, ab)]).
law(( member(As, [_, a, [a|_], [_], [1], ["a"], [f(x)]]), parsed([], As, [], R) ), R,
    [instantiation_error, type_error(list(atom), a), instantiation_error, instantiation_error,
     type_error(atom, 1), type_error(atom, "a"), type_error(atom, f(x))]).

/* How the options are given back. */
law(( member(How, [[], [output_functor(f)], [output_functor('OPTION')], [duplicated_flags(keepfirst)],
     [duplicated_flags(keeplast)], [duplicated_flags(keepall)], [duplicated_flags(other)],
     [unknown(x)]]), parsed([[opt(a), type(integer), shortflags([a])], [opt(b), shortflags([b])],
     [opt(c), default(z)]], ['-a1', x, '-bu', '-a2', y, '-bv', '-a3'], How, R) ), How-R,
    [[]-([c(z), b(v), a(3)]-[x, y]), [output_functor(f)]-([f(c, z), f(b, v), f(a, 3)]-[x, y]),
     [output_functor('OPTION')]-([c(z), b(v), a(3)]-[x, y]),
     [duplicated_flags(keepfirst)]-([c(z), a(1), b(u)]-[x, y]),
     [duplicated_flags(keeplast)]-([c(z), b(v), a(3)]-[x, y]),
     [duplicated_flags(keepall)]-([c(z), a(1), b(u), a(2), b(v), a(3)]-[x, y]),
     [duplicated_flags(other)]-domain_error(keep_flag, other),
     [unknown(x)]-([c(z), b(v), a(3)]-[x, y])]).
law(( parsed([[opt(a), type(integer), shortflags([a])], [opt(b)]], ['-a1', '-a2'],
     [duplicated_flags(keepall), output_functor(f)], R) ), R, [[f(b, _), f(a, 1), f(a, 2)]-[]]).
law(( member(T, [[[opt(a), shortflags([a])]], [[opt(a)]], [[opt(a), longflags([])]]]),
     parsed(T, [], [allow_empty_flag_spec(false)], R) ), R,
    [[a(_)]-[], domain_error(unique_atom, _), domain_error(unique_atom, _)]).
law(( T = [[opt(a), type(integer), shortflags([a])]], member(G, [opt_parse(T, ['-a1', x], [a(1)], [x]),
     opt_parse(T, ['-a1', x], [a(2)], _), opt_parse(T, ['-a1', x], _, [y])]),
     ( G -> R = yes ; R = no ) ), R, [yes, no, no]).
law(( current_prolog_flag(argv, Old), set_prolog_flag(argv, [program, '-d5', x]), table(T),
     opt_arguments(T, Os, Ps), set_prolog_flag(argv, Old), memberchk(depth(D), Os) ), D-Ps,
    [5-[program, x]]).
law(( T = [[opt(a), type(integer), shortflags([a])]], findall(A, ( between(1, 50000, I),
     ( I mod 2 =:= 0 -> atom_concat('-a', I, A) ; atom_concat(x, I, A) ) ), As),
     opt_parse(T, As, Os, Ps, [duplicated_flags(keepall)]), length(Os, N), length(Ps, M),
     last(Os, L) ), N-M-L, [25000-25000-a(50000)]).
law(( T = [[opt(a), shortflags([a])]], member(G, [opt_parse(T, ['-a1', x], _, _),
     opt_parse(T, [], _, _, []), opt_help(T, _)]), call_cleanup(G, D = yes), D == yes ), x, [x, x, x]).

/* The text of help has a line for each option with flags. */
helped(T, Lines) :- opt_help(T, H), atomic_list_concat(Lines, '\n', H).
law(( table(T), helped(T, H) ), H,
    [['--mode           -m     atom=SCAN     what is done, one of',
     '                                          SCAN: read all',
     '                                          MAKE: write numbers',
     '--rebuild-cache  -r     boolean=true  build the cache again',
     '--heat-limit     -t,-h  float=0.1     ', '--depths,',
     '--iters          -i,-d  K:integer=3   stop after K steps',
     '--term                  term=[1,2]    a term', '--output-file    -o     FILE:atom=_   ', '']]).
law(( member(T, [[], [[opt(a)]], [[opt(a), shortflags([a])]], [[opt(a), type(atom), shortflags([a, b]),
     default('A b'), help('')], [opt(b), type(float), longflags([long]), default(1.5), meta(''),
     help(x)], [opt(c), longflags([c]), default(f("s", 'T', 1+2)), help([x, '', 3])]]]),
     helped(T, H) ), H,
    [[''], [''], ['  -a  term=_  ', ''], ['        -a,-b  atom=A b         ',
     '--long         float=1.5        x', '--c            term=f(s,T,1+2)  x',
     '                                  ', '                                  3', '']]).
/* Texts are broken at blanks, and never made narrower than 40. */
law(( member(D, [x, 'a-default-value-that-is-quite-long']), numlist(1, 40, L),
     atomic_list_concat(L, ' ', H0), atom_concat(H0, '  two  blanks', H1),
     helped([[opt(a), type(atom), default(D), shortflags([a]), help(H1)]], H) ), H,
    [['  -a  atom=x  1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24',
     '                25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40  two  blanks', ''],
     ['  -a  atom=a-default-value-that-is-quite-long  1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16',
     '                                                 17 18 19 20 21 22 23 24 25 26 27 28 29',
     '                                                 30 31 32 33 34 35 36 37 38 39 40  two ',
     '                                                 blanks', '']]).
law(( member(Fs, [[a, b], [a, b, longer], [longest, a, b, c], [longer, a, bc, d, e]]),
     helped([[opt(a), type(atom), longflags(Fs), shortflags([x])]], H) ), H,
    [['--a,', '--b  -x  atom=_  ', ''], ['--a, --b,', '--longer  -x  atom=_  ', ''],
     ['--longest,', '--a, --b,', '--c        -x  atom=_  ', ''],
     ['--longer,', '--a, --bc,', '--d, --e  -x  atom=_  ', '']]).
law(( member(T, [_, [[opt(a), other(1)]], [[opt(a), shortflags([a]), help(1)]]]),
     catch(opt_help(T, _), error(E, _), true) ), E,
    [instantiation_error, domain_error(opt_spec, other), type_error(list, 1)]).

:- initialization(( check_laws(option_tables), halt )).
