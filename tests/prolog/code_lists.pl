:- use_module(laws).
:- use_module(library(charsio)).
:- use_module(library(codesio)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Lists of character codes that are read from and written to. */

/* Writing. A tail after the codes stays open, or is what is given. */
law(( member(G-C, [format_to_chars("a~w", [1], C)-C, format_to_chars('a~w', x, C)-C,
     format_to_chars("~q", ['A b'], C, `x`)-C, format_to_chars("a~tb~5|c", [], C)-C,
     format_to_chars("\u00e9~w", ['\u20ac'], C)-C, write_to_chars('A b'+[1], C)-C,
     write_to_chars("s", C)-C, write_to_chars(1.5, C, `z`)-C, atom_to_chars(abc, C)-C,
     atom_to_chars(12, C)-C, atom_to_chars('', C, `x`)-C, number_to_chars(12, C)-C,
     number_to_chars(1.5, C, `x`)-C, format_to_codes("a~w", [1], C)-C,
     format_to_codes("a", [], C, `x`)-C, write_to_codes('A b', C)-C, write_to_codes(a, C, `x`)-C,
     write_term_to_codes(f('A b', "s"), C, [quoted(true)])-C,
     write_term_to_codes(1+2, C, `x`, [ignore_ops(true)])-C]), call(G), string_codes(S, C) ), S,
    ["a1", "ax", "'A b'x", "a   bc", "é€", "A b+[1]", "s", "1.5z", "abc", "12", "x", "12", "1.5x", "a1",
     "ax", "A b", "ax", "f('A b',\"s\")", "+(1,2)x"]).
law(( member(G-C-T, [format_to_chars("a", [], C, T)-C-T, write_to_chars(a, C, T)-C-T,
     atom_to_chars(abc, C, T)-C-T, number_to_chars(1, C, T)-C-T,
     with_output_to_chars(write(a), C, T)-C-T, with_output_to_codes(write(a), C, T)-C-T,
     write_term_to_codes(a, C, T, [])-C-T]), call(G) ), C-T,
    [[97|A]-A, [97|B]-B, [97, 98, 99|C]-C, [49|D]-D, [97|E]-E, [97|F]-F, [97|G]-G]).
law(( atom_to_chars(A, `abc`), number_to_chars(N, `12`), ( write_to_chars(a, `a`) -> X = yes ; X = no ),
     ( write_to_chars(a, `b`) -> Y = yes ; Y = no ) ), [A, N, X, Y], [[abc, 12, yes, no]]).
law(( member(G, [format_to_chars("a~w", [], _), format_to_chars(_, [], _), atom_to_chars(f(x), _),
     atom_to_chars(_, _), number_to_chars(a, _), number_to_chars(_, _, _), number_to_chars('1', _, _),
     write_term_to_codes(a, _, foo), write_term_to_codes(a, _, _), format_to_codes("~a", [f(x)], _)]),
     catch(G, error(E, _), true) ), E,
    [format('not enough arguments'), instantiation_error, type_error(atom, f(x)), instantiation_error,
     type_error(number, a), instantiation_error, type_error(number, '1'), type_error(list, foo),
     instantiation_error, format_argument_type(a, f(x))]).

/* What a goal writes. It has one answer. */
law(( member(G-C, [with_output_to_chars(write(abc), C)-C,
     with_output_to_chars((write(a) ; write(b)), C)-C,
     with_output_to_chars((write(a), fail ; write(b)), C)-C, with_output_to_chars(true, C)-C,
     with_output_to_chars((write(S, abc), write(d)), S, C, `x`)-C,
     with_output_to_codes(write(abc), C)-C, with_output_to_codes(write(abc), C, `x`)-C,
     with_output_to_codes(write(U, abc), U, C, [])-C]), call(G), string_codes(T, C) ), T,
    ["abc", "a", "ab", "", "abcdx", "abc", "abcx", "abc"]).
law(( with_output_to_chars(member(X, [1, 2]), C) ), X-C, [1-[]]).
law(( member(G, [with_output_to_chars(fail, _), with_output_to_codes(fail, _, _),
     with_output_to_chars(write(a), `b`)]), ( G -> R = yes ; R = no ) ), R, [no, no, no]).
law(( member(G, [_, 1, ( write(a), throw(oops) ), atom_length(_, _)]),
     catch(with_output_to_chars(G, _), E0, true), ( E0 = error(E, _) -> true ; E = E0 ) ), E,
    [instantiation_error, type_error(callable, 1), oops, instantiation_error]).

/* Reading, with or without a full stop. */
law(( member(T, [`foo(X, Y, X)`, `foo.`, "foo(X)", 'foo(X)', `foo. bar.`, [], `1 + 2`, [a, b], `a % c`,
     `"s"`, `'A b'. `]), read_from_chars(T, A), read_from_codes(T, B),
     read_term_from_chars(T, C, []) ), [A, B, C],
    [[foo(A, _, A), foo(B, _, B), foo(C, _, C)], [foo, foo, foo], [foo(_), foo(_), foo(_)],
     [foo(_), foo(_), foo(_)], [foo, foo, foo], [end_of_file, end_of_file, end_of_file],
     [1+2, 1+2, 1+2], [ab, ab, ab], [a, a, a], ["s", "s", "s"], ['A b', 'A b', 'A b']]).
law(( member(T, [`a b`, `foo(`, f(x), [102|_]]), catch(read_from_codes(T, _), error(E, _), true) ), E,
    [syntax_error(operator_expected), syntax_error(end_of_clause), type_error(string, f(x)),
     instantiation_error]).
law(( read_term_from_codes(`foo(X, Y, X)`, T, [variable_names(Vs), singletons(Ss)]) ), T-Vs-Ss,
    [foo(A, B, A)-['X'=A, 'Y'=B]-['Y'=B]]).
law(( open_chars_stream(`ab. c.`, S), read(S, A), read(S, B), read(S, C), close(S),
     open_codes_stream("x\ny", T), get_char(T, D), get_char(T, E), line_count(T, L),
     close(T) ), [A, B, C, D, E, L], [[ab, c, end_of_file, x, '\n', 2]]).
law(( member(X, [_, f(x)]), catch(open_codes_stream(X, _), error(E, _), true) ), E,
    [instantiation_error, type_error(string, f(x))]).
law(( length(L, 100000), write_to_codes(L, Cs), read_from_codes(Cs, M), length(M, N), L \== M ), N,
    [100000]).
law(( member(G, [format_to_chars("a", [], _), read_from_chars(`a`, _),
     with_output_to_chars(member(_, [1, 2]), _), with_output_to_codes(member(_, [1, 2]), _, _, _)]),
     call_cleanup(G, D = yes), D == yes ), x, [x, x, x, x]).

:- initialization(( check_laws(code_lists), halt )).
