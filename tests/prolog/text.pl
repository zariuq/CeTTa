% Characters beyond ASCII in atoms, variables and operators, text in other
% encodings, and the library of string operations.
:- use_module(laws).
:- use_module(library(utf8)).
:- use_module(library(strings)).
:- discontiguous law/3.
:- encoding(utf8).

quoted(T, S) :- with_output_to(string(S), writeq(T)).
readable(Text, T) :- term_to_atom(T, Text).

law(quoted('été', S), S, ["été"]).
law(quoted('Été', S), S, ["'Été'"]).
law(quoted('αβγ', S), S, ["αβγ"]).
law(quoted('Αβγ', S), S, ["'Αβγ'"]).
law(quoted('日本', S), S, ["日本"]).
law(quoted('a²', S), S, ["a²"]).
law(quoted('a b', S), S, ["'a b'"]).
law(quoted('a\u00a0b', S), S, ["'a b'"]).
law(quoted('∀', S), S, ["∀"]).
law(quoted('∀∃', S), S, ["'∀∃'"]).
law(quoted('a∀', S), S, ["'a∀'"]).
law(quoted('→', S), S, ["→"]).
law(quoted('\t\n\\', S), S, ["'\\t\\n\\\\'"]).
law(quoted('\x1\', S), S, ["'\\x1\\'"]).
law(quoted('\u200b', S), S, ["'​'"]).
law(quoted("été\n", S), S, ["\"été\\n\""]).
law(quoted(f('B', 'é', []), S), S, ["f('B',é,[])"]).
law(quoted('[]', S), S, ["'[]'"]).
law(quoted({}, S), S, ["{}"]).
law(quoted('/*', S), S, ["'/*'"]).
law(quoted(-(1), S), S, ["- 1"]).
law(quoted(- a, S), S, ["-a"]).
law(quoted(1 - -1, S), S, ["1- -1"]).
law(quoted(a = (\+ b), S), S, ["a=(\\+b)"]).
law(quoted(-(-(1)), S), S, ["- - 1"]).
law(quoted([(a, b), (c :- d)], S), S, ["[(a,b),(c:-d)]"]).
law((readable('Été = 1', T), T = (V = 1), var(V)), x, [x]).
law((readable('été(Ω)', T), T =.. [F, V], var(V)), F, [été]).
law(readable('日本(1)', T), T, [日本(1)]).
law(readable('f(_été)', T), T, [f(_)]).
law(readable('0''é', T), T, [233]).
law(readable('"\\u00e9\\x41\\"', T), T, ["éA"]).
try(readable('''a\\
b''', T), T).
law(readable('0x1F + 0o17 + 0b101 + 16''ff', T), T, [31+15+5+255]).
law(readable('1_000_000', T), T, [1000000]).
law(readable('1.0Inf', T), T, [1.0Inf]).
law(readable('1r3', T), T, [1r3]).
law(readable('f(', _), x, raises(syntax_error(end_of_clause))).
law(readable('f(a))', _), x, raises(syntax_error(cannot_start_term))).
law(readable('a b', _), x, raises(syntax_error(operator_expected))).
law(readable('', _), x, raises(syntax_error(end_of_string))).
law((atom_to_term('p(X, Y, X)', T, B)), T-B, [p(A, B, A)-['X'=A, 'Y'=B]]).

law((upcase_atom('été', X)), X, ['ÉTÉ']).
law((downcase_atom('ÉTÉ', X)), X, [été]).
law((string_upper("straße", X)), X, ["STRAßE"]).
law((char_type('é', alpha)), x, [x]).
law((char_type('1', digit(W))), W, [1]).
law((code_type(0'\s, space)), x, [x]).
law((char_type('Ω', upper(L))), L, [ω]).
law((char_type(a, csym)), x, [x]).
law((atom_length('日本', N)), N, [2]).
law((sub_atom('日本語', 1, 1, A, S)), A-S, [1-本]).
law((atom_codes('é€😀', L)), L, [[233, 8364, 128512]]).
law((char_code(C, 0x1F600)), C, [😀]).
law((char_code(_, 0x110000)), x, raises(type_error(character_code, 1114112))).
law((char_code(_, -1)), x, raises(type_error(character_code, -1))).

law((phrase(utf8_codes([0'a, 0xe9, 0x20ac, 0x1f600]), B)), B,
    [[97, 195, 169, 226, 130, 172, 240, 159, 152, 128]]).
law((phrase(utf8_codes(Cs), [97, 195, 169, 226, 130, 172, 240, 159, 152, 128])), Cs,
    [[97, 233, 8364, 128512]]).
law((string_bytes("é€", B, utf8)), B, [[195, 169, 226, 130, 172]]).
law((string_bytes(S, [195, 169], utf8)), S, ["é"]).
law((string_bytes("é", B, iso_latin_1)), B, [[233]]).
law((string_bytes("€", _, iso_latin_1)), x, raises(representation_error(encoding))).
law((string_bytes("aé", B, utf16be)), B, [[0, 97, 0, 233]]).
law((string_bytes("aé", B, utf16le)), B, [[97, 0, 233, 0]]).
law((string_bytes(S, [0, 97, 0, 233], utf16be)), S, ["aé"]).
law((string_bytes("x", _, nosuch)), x, raises(domain_error(encoding, nosuch))).
law((string_bytes(_, _, utf8)), x, raises(instantiation_error)).

law((split_string("a.b.c", ".", "", L)), L, [["a", "b", "c"]]).
law((split_string("  a b  ", "", " ", L)), L, [["a b"]]).
law((split_string("/home//jan///nice/path", "/", "", L)), L,
    [["", "home", "", "jan", "", "", "nice", "path"]]).
law((split_string("//a//b//", "/", "/", L)), L, [["a", "b"]]).
law((split_string("a, b ,c", ",", " ", L)), L, [["a", "b", "c"]]).
law((split_string("", "", "", L)), L, [[""]]).
law((string_lines("a\nb\n", L)), L, [["a", "b"]]).
law((string_lines(S, ["a", "b"])), S, ["a\nb\n"]).
law((dedent_lines("  a\n    b\n", L, [])), L, ["a\n  b\n"]).
law((indent_lines("  ", "a\nb", L)), L, ["  a\n  b"]).
law((interpolate_string("a {x} b", S, [x = 1], [])), S, ["a {x} b"]).
law((interpolate_string("a {y} b", S, [x = 1], [])), S, ["a {y} b"]).
law((read_term_from_atom('p(X)', T, [])), T, [p(_)]).
law((atomic_list_concat(L, ",", 'a,b,c')), L, [[a, b, c]]).
law((atomic_list_concat([a, _], x)), x, raises(instantiation_error)).
law((atomic_list_concat([a, "b", 1, 2.5], X)), X, ['ab12.5']).
law((atomic_list_concat(L, '', abc)), L, raises(domain_error(non_empty_atom, ''))).
law((term_string(T, "f(X)")), T, [f(_)]).
law((sub_string("hello", B, 2, 0, S)), B-S, [3-"lo"]).
law((string_code(1, "abc", C)), C, [97]).
law((string_code(0, "abc", _)), x, []).
law((string_code(4, "abc", _)), x, []).
law((string_code(-1, "abc", _)), x, raises(domain_error(not_less_than_zero, -1))).
law((char_type(X, digit(5))), X, ['5']).
law((text_concat(X, Y, ab)), X-Y, raises(existence_error(procedure, text_concat/3))).
law((text_concat("a", b, X)), X, raises(existence_error(procedure, text_concat/3))).
law((text_concat(X, b, ab)), X, raises(existence_error(procedure, text_concat/3))).
law((text_to_string([a, b], S)), S, ["ab"]).
law((text_to_string([0'a, 0'b], S)), S, ["ab"]).
law((text_to_string(_, _)), x, raises(instantiation_error)).
law((normalize_space(atom(A), "  a   b ")), A, ['a b']).
law((normalize_space(string(A), "")), A, [""]).
law((normalize_space(codes(A, T), "a\t\nb"), T = []), A, [[97, 32, 98]]).
law((dwim_match(helloWorld, hello_world, D)), D, [separated]).
law((dwim_match(world_hello, hello_world, D)), D, [transposed_word]).
law((dwim_match(abc, abd)), x, [x]).
law((dwim_match(abc, xyz)), x, []).

:- initialization(( check_laws(text), halt )).
