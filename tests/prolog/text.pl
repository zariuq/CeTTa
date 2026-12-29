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
law((member(S, ["foo(", ".", "( ", "[a, "]), catch(read_term_from_atom(S, T, []), error(E, _), T = E)), T,
    [syntax_error(end_of_clause), syntax_error(end_of_clause), syntax_error(end_of_clause), syntax_error(end_of_clause)]).
law(term_string(_, "foo(", []), x, raises(syntax_error(end_of_clause))).
law((member(S, ["", " ", "% a", "/* a */ ", "end_of_file"]), term_string(T, S, [variable_names(V)])), T-V,
    [end_of_file-[], end_of_file-[], end_of_file-[], end_of_file-[], end_of_file-[]]).
law(term_string(_, "% a"), x, raises(syntax_error(end_of_string))).
law(term_string(T, "end_of_file"), T, [end_of_file]).
law((sub_string("hello", B, 2, 0, S)), B-S, [3-"lo"]).
law((string_code(1, "abc", C)), C, [97]).
law((string_code(0, "abc", _)), x, []).
law((string_code(4, "abc", _)), x, []).
law((string_code(-1, "abc", _)), x, raises(domain_error(not_less_than_zero, -1))).
law((char_type(X, digit(5))), X, ['5']).
law((code_type(X, digit(W)), W >= 8), X-W, [0'8-8, 0'9-9]).
law((char_type(X, paren(C)), X == '['), C, [']']).
law((char_type(a, T), T = to_upper(_)), T, [to_upper(a)]).
law(aggregate_all(count, char_type(_, csymf), N), N, [53]).
law(char_type("ab", alpha), x, raises(type_error(character, "ab"))).
law(code_type(-1, T), T, [end_of_file]).
law((char_type(X, end_of_file)), X, [end_of_file]).
law((code_type(X, end_of_file)), X, [-1]).
law(char_type(a, foo), x, raises(type_error(char_type, foo))).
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

% A text given as a list: the first obstacle in it counts. Its first element
% tells whether it is one of characters or of codes.
law((atom_codes(A, [foo|b])), A, raises(type_error(character_code, foo))).
law((atom_codes(A, [0'a, b])), A, raises(type_error(character_code, b))).
law((atom_codes(A, [0'a, _|b])), A, raises(instantiation_error)).
law((atom_chars(A, [a, 0'b])), A, raises(type_error(character, 98))).
law((atom_chars(A, [a|b])), A, raises(type_error(list, [a|b]))).
law((atom_chars(abc, [a|T])), T, [[b, c]]).
law((atom_length([a, f(x)], _)), x, raises(type_error(character, f(x)))).
law((atom_length([a|b], _)), x, raises(type_error(string, [a|b]))).
law((atom_length([a, b], N)), N, [2]).
law((L = [a|L], atom_length(L, _)), x, raises(type_error(string, _))).
law((L = [a, _|L], atom_length(L, _)), x, raises(instantiation_error)).
law((L = [a|L], string_chars("aa", L)), x, []).
law((string_codes("abc", "abc")), x, [x]).
law((string_codes([0'a, _], "ab")), x, []).
law((string_codes([0'a, _], _)), x, raises(instantiation_error)).
law((text_to_string([foo], S)), S, raises(type_error(character_code, foo))).
law((char_code(ab, _)), x, raises(type_error(character, ab))).
law((char_code(_, 4294967296)), x, raises(representation_error(int(4294967296)))).

% Texts of any kind that are compared.
law((atom_string(12, "12")), x, [x]).
law((atom_string([a, b], S)), S, ["ab"]).
law((atom_string(X, [a, b])), X, [ab]).
law((atom_string(f(x), S)), S, raises(type_error(atom, f(x)))).
law((atom_string(X, f(x))), X, raises(type_error(string, f(x)))).
law((atom_string([a|_], S)), S, raises(type_error(atom, [a|_]))).
law((string_to_atom([a, b], X)), X, [ab]).
law((text_to_string("abc", [a|_])), x, []).
law((text_to_string(abc, "abc")), x, [x]).
law((upcase_atom(abc, "ABC")), x, [x]).
law((upcase_atom(_, 'ABC')), x, raises(instantiation_error)).
law((upcase_atom(abc, f(x))), x, raises(type_error(atom, f(x)))).
law((atomic_concat(a, 1, X)), X, [a1]).
law((atomic_concat(a, _, ab)), x, raises(instantiation_error)).

% Numbers in texts.
law((atom_number('0\'a', N)), N, [97]).
law((atom_number('1 000', N)), N, [1000]).
law((atom_number(' 12', N)), N, []).
law((atom_number('12 ', N)), N, []).
law((atom_number('+12', N)), N, [12]).
law((atom_number('٠١٢٣٤٥٦٧٨٩', N)), N, [123456789]).
law((number_string(N, "+१२३.४५e-२")), N, [1.2345]).
law((number_string(N, "१२३r४५")), N, [41r15]).
law((number_codes(N, [32,45,1633,1634,1635])), N, [-123]).
law((number_chars(N, ['１','２','_','３'])), N, [123]).
law((member(S, ["1२","१२.34","१२e3","١r2","०xFF","0x१","२'१०","𝟘𝟬","1¹"]),
     number_string(_, S)), S, []).
law(number_string(N, "0'९"), N, [2415]).
law(number_codes(N, [48,39,92]), N, [92]).
law(number_string(_, "0'\\n"), x, []).
law((atom_number(X, 1r3)), X, ['1r3']).
law((atom_number(_, foo)), x, raises(type_error(number, foo))).
law((atom_number(12, 12)), x, []).
law((number_codes(N, " 12")), N, [12]).
law((number_codes(N, "12 ")), N, raises(syntax_error(illegal_number))).
law((number_string(12, ['1', '2'])), x, [x]).
law((number_string(foo, _)), x, raises(type_error(number, foo))).
law((number_string(_, ['1'|b])), x, raises(type_error(string, ['1'|b]))).
law((name(X, "12")), X, [12]).
law((name(X, "12x")), X, ['12x']).
law((name(X, [])), X, ['']).
law((name('12', "12")), x, []).
law((name('12', [0'1, 0'2])), x, [x]).
law((name(12, [0'1|T])), T, [[50]]).

% Places in a text.
law((sub_atom(ab, B, L, A, S)), B-L-A-S,
    [0-0-2-'', 0-1-1-a, 0-2-0-ab, 1-0-1-'', 1-1-0-b, 2-0-0-'']).
law((sub_atom('été', B, 1, A, S)), B-A-S, [0-2-é, 1-1-t, 2-0-é]).
law((sub_atom('éaéaé', B, _, A, 'éaé')), B-A, [0-2, 2-0]).
law((sub_atom('éb', B, _, _, '')), B, [0, 1, 2]).
law((sub_atom('日本語', _, 1, 0, S)), S, [語]).
law((sub_atom(abc, 18446744073709551615, _, _, S)), S, []).
law((sub_atom(abc, _, 18446744073709551616, _, S)), S,
    raises(representation_error(size_t(18446744073709551616)))).
law((sub_atom(abc, _, _, -1, S)), S, raises(domain_error(not_less_than_zero, -1))).
law((sub_atom(abc, a, b, _, S)), S, raises(type_error(integer, a))).
law((atom_concat(X, Y, 'éa')), X-Y, [''-'éa', é-a, 'éa'-'']).
law((atom_concat(X, a, 'éa')), X, [é]).
law((atom_concat(X, b, 'éa')), X, []).
law((call_cleanup(atom_concat(X,X,abab),D=true),D==true),X,[ab]).
law((X=Y,call_cleanup(atom_concat(X,Y,'αβαβ'),D=true),D==true),X,[αβ]).
law((call_cleanup(string_concat(X,X,"γγ"),D=true),D==true),X,["γ"]).
law((call_cleanup(atom_concat(X,X,''),D=true),D==true),X,['']).
law((freeze(X,Y=woke),atom_concat(X,X,abab)),X-Y,[ab-woke]).
law(atom_concat(X,X,abac),X,[]).
law(atom_concat(X,X,'πa'),X,[]).
law((call_cleanup(atom_concat(X,Y,aa),D=true),var(D)),X-Y,[''-aa,a-a]).
law((string_concat(X, Y, "日a")), X-Y, [""-"日a", "日"-"a", "日a"-""]).
law((string_code(I, "aba", C)), I-C, [1-97, 2-98, 3-97]).
law((string_code(I, "aéa", a)), I, [1, 3]).
law((string_code(_, "abc", foo)), x, raises(type_error(character, foo))).
law((string_code(1, "abc", foo)), x, []).
law((string_code(_, 12, _)), x, raises(type_error(string, 12))).
law((get_string_code(2, "aé", C)), C, [233]).
law((get_string_code(4, "abc", _)), x, raises(domain_error(range(1, 3), 4))).
law((get_string_code(9223372036854775808, "abc", _)), x,
    raises(representation_error(int64_t(9223372036854775808)))).
law((sub_atom_icasechk('Hello World', S, world)), S, [6]).
law((sub_atom_icasechk('hello world', S, 'World')), S, []).
law((sub_atom_icasechk('hello world', 2, llo)), x, [x]).

% Fields. Of several separators in a row that are padding, too, one counts.
law((split_string("a//b", "/", "/ ", L)), L, [["a", "b"]]).
law((split_string("/", "/", "/ ", L)), L, [[""]]).
law((split_string("/ /", "/ ", " ", L)), L, [["", "", "", ""]]).
law((split_string("a日b", "日", "", L)), L, [["a", "b"]]).
law((split_string("a", "", "", foo)), x, raises(type_error(list, foo))).
law((atomic_list_concat([a, X], ',', 'a,b')), X, [b]).
law((atomic_list_concat([a, _, f(x)|b], ',', 'a,b')), x, []).
law((atomic_list_concat([a|b], ',', _)), x, raises(type_error(list, b))).
law((atomic_list_concat([a, f(x)], ',', _)), x, raises(type_error(text, f(x)))).
law((L = [a|L], atomic_list_concat(L, _)), x, raises(type_error(list, _))).
law((atomics_to_string([a|T], ',', "a,b")), T, [[b]]).
law((atomics_to_string([a, _], ',', "a,b")), x, raises(instantiation_error)).

% What a conversion builds can be changed in place.
law((atom_codes(abc, L), setarg(1, L, 0'x)), L, [[120, 98, 99]]).
law((atom_chars(abc, L), setarg(1, L, x)), L, [[x, b, c]]).
law((number_codes(12, L), setarg(1, L, x)), L, [[x, 50]]).
law((split_string("a b", " ", "", L), setarg(1, L, x)), L, [[x, "b"]]).
law((atomic_list_concat(L, ',', 'a,b'), setarg(1, L, x)), L, [[x, b]]).

:- initialization(( check_laws(text), halt )).
