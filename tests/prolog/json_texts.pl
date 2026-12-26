:- use_module(laws).
:- use_module(library(json)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* JSON texts: what they mean as terms and as dicts, where an error is, and how terms are written. */

/* A text is read, and what stands behind the value stays in the stream. */
reads(Text, Options, Term, Rest) :-
    setup_call_cleanup(open_string(Text, S), ( json_read(S, Term, Options), read_string(S, _, Rest) ),
        close(S)).
reads(Text, Term) :- reads(Text, [], Term, _).
dict(Text, Options, Dict) :-
    setup_call_cleanup(open_string(Text, S), json_read_dict(S, Dict, Options), close(S)).
law(( member(X, ["1", "-1", "1.5", "true", "false", "null", "\"a b\"", "[]", "[ ]", "[1, \"x\", null]",
     "{}", "{ }", "{\"a\":1, \"b\" : [2]}", " \t\r\n[ 1 , 2 ]", "{\"a\":1,\"a\":2}",
     "{\"1\":{\"\":[]}}"]), reads(X, T) ), T,
    [1, -1, 1.5, @(true), @(false), @(null), 'a b', [], [], [1, x, @(null)], json([]), json([]),
     json([a=1, b=[2]]), [1, 2], json([a=1, a=2]), json(['1'=json([''=[]])])]).
law(( member(X, ["1 2", "[1]]", "{\"a\":1} x", "\"x\"y", "true1", "[1]\n[2]", "1,", "null "]),
     reads(X, [], T, R) ), T-R,
    [1-" 2", [1]-"]", json([a=1])-" x", x-"y", @(true)-"1", [1]-"\n[2]", 1-",", @(null)-" "]).
law(( member(X, ["[1,]", "{\"a\":1,}", "[1,2 , ]", "[[1,],]"]), reads(X, T) ), T,
    [[1], json([a=1]), [1, 2], [[1]]]).
law(( member(X, ["01", "1.", "-0", "-0.0", "1e5", "1E-2", "1.5e+3", "123456789012345678901234567890",
     "[00.5]", "1e-400"]), reads(X, T) ), T,
    [1, 1, 0, -0.0, 1.0e+05, 0.01, 1500.0, 123456789012345678901234567890, [0.5], 0.0]).
law(( member(X, ["", "  "]), reads(X, [end_of_file(eof)], T, _) ), T, [eof, eof]).
law(( reads("[1] [2]", [end_of_file(eof)], _, R), open_string(R, S),
     json_read(S, A, [end_of_file(eof)]), json_read(S, B, [end_of_file(eof)]) ), A-B, [[2]-eof]).
law(( open_string("{\"a\":1}\n[2]", S), json_read_dict(S, A), json_read_dict(S, B),
      json_read_dict(S, C, [end_of_file(end)]) ), [A, B, C], [[#{a:1}, [2], end]]).

/* Numbers in a row, and other values among them. */
law(( member(X, ["[1,2,3]", "[1 , -2,\n3.5]", "[1,2,\"a\",3,4]", "[1,\"a\",2,\"b\"]", "[1,2,[3,4],5,6]",
     "[[1,2],[3,4]]", "[1,2,{\"a\":3},4]", "[1,true,2,3,null]", "[01,1.,2]", "[1,2,]",
     "[1.0e+10,1.5E3]"]), reads(X, T) ), T,
    [[1, 2, 3], [1, -2, 3.5], [1, 2, a, 3, 4], [1, a, 2, b], [1, 2, [3, 4], 5, 6], [[1, 2], [3, 4]],
     [1, 2, json([a=3]), 4], [1, @(true), 2, 3, @(null)], [1, 1, 2], [1, 2], [1.0e+10, 1500.0]]).
law(( member(X, ["[1 2]", "[1, 2 3]", "[1,,2]", "[1,2", "[1,2,", "[1,2}", "[1, -, 2]", "[1, - 2]",
     "[1, +2]", "[1,\n2,\n3 4]", "[1,2,\n x]", "[1.2.3]", "[1,2:3]", "[1,e]", "[1,2 e]", "[10 000]",
     "[1\n000, 2]"]), catch(reads(X, _), error(E, stream(_, L, P, C)), true) ), E-[L, P, C],
    [syntax_error(json(illegal_array))-[1, 4, 4], syntax_error(json(illegal_array))-[1, 7, 7],
     syntax_error(json(illegal_json))-[1, 4, 4], syntax_error(json(illegal_array))-[1, 4, 4],
     syntax_error(json(illegal_json))-[1, 5, 5], syntax_error(json(illegal_array))-[1, 5, 5],
     syntax_error(illegal_number)-[1, 5, 5], syntax_error(illegal_number)-[1, 5, 5],
     syntax_error(json(illegal_json))-[1, 5, 5], syntax_error(json(illegal_array))-[3, 3, 10],
     syntax_error(json(illegal_json))-[2, 2, 8], syntax_error(illegal_number)-[1, 6, 6],
     syntax_error(json(illegal_array))-[1, 5, 5], syntax_error(json(illegal_json))-[1, 4, 4],
     syntax_error(json(illegal_array))-[1, 6, 6], syntax_error(json(illegal_array))-[1, 5, 5],
     syntax_error(json(illegal_array))-[2, 1, 4]]).
law(( numlist(1, 100000, L), with_output_to(string(S), json_write(current_output, L)), reads(S, T),
     T == L, string_length(S, N) ), N, [888897]).
law(( findall(X, ( between(1, 20000, I), X is I/7.0 ), L), member(W, [0, 72]),
     with_output_to(string(S), json_write(current_output, L, [width(W)])), reads(S, T), T == L ), W,
    [0, 72]).

/* Texts and their escapes. */
law(( member(X, ["\"\\\"\\\\\\/\"", "\"\\b\\f\\n\\r\\t\"", "\"\\u0041\\u00e9\\u00E9\"",
     "\"\\ud83d\\ude00\"", "\"a\nb\"", "\"\\u0000\"", "\"\u00e9\u20ac\""]), reads(X, T),
     atom_codes(T, Cs) ), Cs,
    [[34, 92, 47], [8, 12, 10, 13, 9], [65, 233, 233], [128512], [97, 10, 98], [0], [233, 8364]]).
law(( length(L, 200000), maplist(=(0'a), L), string_codes(S, L), format(string(X), "\"~s\"", [L]),
     dict(X, [], T), T == S ), yes, [yes]).

/* Where an error is: the line, the place in the line, and the number of characters before it. */
wrong(Text, Options, E, Place) :-
    catch(( setup_call_cleanup(open_string(Text, S), json_read(S, _, Options), close(S)), E = none ),
        error(E, C), true),
    ( nonvar(C), C = stream(_, L, P, N) -> Place = [L, P, N] ; Place = C ).
wrong(Text, E, Place) :- wrong(Text, [], E, Place).
law(( member(X, ["", " \n ", "x", "[", "[1", "[1,", "{", "{\"a\"", "{\"a\":", "{\"a\":1", "]", "}",
     "[,1]", "[1}", "{\"a\"}", "{\"a\" 1}", "{\"a\":1 \"b\":2}", "{a:1}", "{1:2}", "{\"a\":1]", "{,}",
     "+1", ".5", "'a'", "/* c */ 1", "[\n1,\n x]"]), wrong(X, E, P) ), E-P,
    [syntax_error(json(unexpected_end_of_file))-[1, 0, 0],
     syntax_error(json(unexpected_end_of_file))-[2, 1, 3], syntax_error(json(illegal_json))-[1, 1, 1],
     syntax_error(json(illegal_json))-[1, 1, 1], syntax_error(json(illegal_array))-[1, 2, 2],
     syntax_error(json(illegal_json))-[1, 3, 3], syntax_error(json(illegal_json))-[1, 1, 1],
     syntax_error(json(illegal_json))-[1, 4, 4], syntax_error(json(unexpected_end_of_file))-[1, 5, 5],
     syntax_error(json(illegal_object))-[1, 6, 6], syntax_error(json(illegal_json))-[1, 1, 1],
     syntax_error(json(illegal_json))-[1, 1, 1], syntax_error(json(illegal_json))-[1, 2, 2],
     syntax_error(json(illegal_array))-[1, 3, 3], syntax_error(json(illegal_json))-[1, 5, 5],
     syntax_error(json(illegal_json))-[1, 6, 6], syntax_error(json(illegal_object))-[1, 8, 8],
     syntax_error(json(illegal_json))-[1, 2, 2], syntax_error(json(illegal_json))-[1, 2, 2],
     syntax_error(json(illegal_object))-[1, 7, 7], syntax_error(json(illegal_json))-[1, 2, 2],
     syntax_error(json(illegal_json))-[1, 1, 1], syntax_error(json(illegal_json))-[1, 1, 1],
     syntax_error(json(illegal_json))-[1, 1, 1], syntax_error(json(illegal_json))-[1, 1, 1],
     syntax_error(json(illegal_json))-[3, 2, 7]]).
law(( member(X, ["tru", "trux", "fals", "nul", "[tru]", "nxll", "t"]), wrong(X, E, P) ), E-P,
    [syntax_error(json(json_expected(true)))-[1, 3, 3],
     syntax_error(json(json_expected(true)))-[1, 4, 4],
     syntax_error(json(json_expected(false)))-[1, 4, 4],
     syntax_error(json(json_expected(null)))-[1, 3, 3],
     syntax_error(json(json_expected(true)))-[1, 5, 5],
     syntax_error(json(json_expected(null)))-[1, 2, 2],
     syntax_error(json(json_expected(true)))-[1, 1, 1]]).
law(( member(X, ["\"abc", "\"\\", "\"\\x41\"", "\"\\'\"", "\"\\u12\"", "\"\\uzzzz\"", "\"\\ud83d\"",
     "\"\\ud83dx\"", "\"\\ude00\"", "\"\\ud83d\\u0041\"", "\"\\ud83d\\n\"", "[\"a\n\\q\"]"]),
     wrong(X, E, P) ), E-P,
    [syntax_error(json(eof_in_string))-[1, 4, 4], syntax_error(json(illegal_string_escape))-[1, 2, 2],
     syntax_error(json(illegal_string_escape))-[1, 3, 3],
     syntax_error(json(illegal_string_escape))-[1, 3, 3],
     syntax_error(json(hexdigit_expected))-[1, 6, 6], syntax_error(json(hexdigit_expected))-[1, 4, 4],
     syntax_error(json(illegal_surrogate_pair))-[1, 8, 8],
     syntax_error(json(illegal_surrogate_pair))-[1, 8, 8],
     syntax_error(json(illegal_surrogate_pair))-[1, 7, 7],
     syntax_error(json(illegal_surrogate_pair))-[1, 13, 13],
     syntax_error(json(illegal_surrogate_pair))-[1, 9, 9],
     syntax_error(json(illegal_string_escape))-[2, 2, 6]]).
law(( member(X, ["-", "-a", "1.2.3", "1-2", "1.5e", "1e5e5", "1..2", "--1", "[1.5.]"]),
     wrong(X, E, P) ), E-P,
    [syntax_error(illegal_number)-[1, 1, 1], syntax_error(illegal_number)-[1, 1, 1],
     syntax_error(illegal_number)-[1, 5, 5], syntax_error(illegal_number)-[1, 3, 3],
     syntax_error(operator_expected)-string("1.5e . ", 2),
     syntax_error(operator_expected)-string("1e5e5 . ", 2),
     syntax_error(operator_expected)-string("1..2 . ", 0),
     syntax_error(operator_expected)-string("--1 . ", 1), none-_]).
law(( member(X, ["1e", "1-", "1e400"]), wrong(X, E, _) ), E,
    [syntax_error(operator_expected), syntax_error(operator_balance), syntax_error(float_overflow)]).
law(( member(X, ["NaN", "Infinity", "-Infinity", "[1,NaN]"]), wrong(X, E, P) ), E-P,
    [syntax_error(json(illegal_json))-[1, 1, 1], syntax_error(json(illegal_json))-[1, 1, 1],
     syntax_error(illegal_number)-[1, 1, 1], syntax_error(json(illegal_json))-[1, 4, 4]]).
law(( member(X, ["\n\t x", "\n \t x", "[\n        x]", "\n\u00a0 1", "\r\n x"]), wrong(X, E, P) ), E-P,
    [syntax_error(json(illegal_json))-[2, 10, 4], syntax_error(json(illegal_json))-[2, 10, 5],
     syntax_error(json(illegal_json))-[2, 9, 11], syntax_error(json(illegal_json))-[2, 1, 2],
     syntax_error(json(illegal_json))-[2, 2, 4]]).

/* The options say what null, true, false and the texts become. The last of equal options counts, others
 * are for somebody else. */
law(( member(O, [[null(1), true(yes), false(no)], [null(f(a))], [value_string_as(string)],
     [null(1), null(2)], [foo(1), foo], [width(a), step(0)], [true=1]]),
     reads("[null, true, false, \"s\"]", O, T, _) ), T,
    [[1, yes, no, s], [f(a), @(true), @(false), s], [@(null), @(true), @(false), "s"],
     [2, @(true), @(false), s], [@(null), @(true), @(false), s], [@(null), @(true), @(false), s],
     [@(null), @(true), @(false), s]]).
law(( once(reads("null", [null(1)|_], A, _)), catch(reads("null", [_], _, _), error(E, _), true) ), A-E,
    [1-instantiation_error]).
law(( member(O, [[value_string_as(atom)], [value_string_as(string)], [null(null), true(@(true))]]),
     dict("{\"a\":null, \"b\":true, \"c\":\"s\", \"d\":[\"t\"]}", O, D) ), D,
    [#{a:null, b:true, c:s, d:[t]}, #{a:null, b:true, c:"s", d:["t"]},
     #{a:null, b: @(true), c:"s", d:["t"]}]).
law(( member(O, [[null(_)], [true(f(_))], [value_string_as(_)], [value_string_as(codes)],
     [value_string_as(1)], [tag(_)], [tag(1)], [tag("a")], [default_tag(1)], [default_tag("x")],
     [non_finite(foo)], [non_finite(_)], [end_of_file(_)]]),
     catch(reads("[1]", O, _, _), error(E, _), true) ), E,
    [instantiation_error, instantiation_error, instantiation_error,
     type_error(oneof([atom, string]), codes), type_error(oneof([atom, string]), 1),
     instantiation_error, type_error(atom, 1), type_error(atom, "a"), type_error((var;atom), 1),
     type_error((var;atom), "x"), type_error(oneof([error, null, json5]), foo), instantiation_error,
     instantiation_error]).
law(( member(O, [foo, [null(1)|foo], _{null:1}]), ( reads("[1]", O, _, _) -> R = yes ; R = no ) ), R,
    [no, no, no]).
law(( member(X, ["NaN", "Infinity", "-Infinity", "[-Infinity, 1]", "{\"a\":Infinity}"]),
     reads(X, [non_finite(json5)], T, _) ), T,
    [1.5NaN, 1.0Inf, -1.0Inf, [-1.0Inf, 1], json([a=1.0Inf])]).
law(( member(X, ["Nan", "Inf", "-Inf", "-NaN", "+Infinity"]),
     wrong(X, [non_finite(json5)], E, P) ), E-P,
    [syntax_error(json(json_expected('NaN')))-[1, 3, 3],
     syntax_error(json(json_expected('Infinity')))-[1, 3, 3],
     syntax_error(json(json_expected('Infinity')))-[1, 4, 4], syntax_error(illegal_number)-[1, 1, 1],
     syntax_error(json(illegal_json))-[1, 1, 1]]).

/* Dicts. The tag is that of an option, of a pair that the text has, or #. */
tagged(Text, Options, Shown) :- dict(Text, Options, D), shown(D, Shown).
shown(D, dict(Tag, Qs)) :- is_dict(D), !,
    dict_pairs(D, Tag, Ps), maplist([K-V, K-W]>>shown(V, W), Ps, Qs).
shown(L, S) :- is_list(L), !, maplist(shown, L, S).
shown(X, X).
law(( member(O, [[], [default_tag(p)], [default_tag(_)], [tag(type)], [tag(type), default_tag(p)],
     [tag(none)], [tag(n)], [tag(b)], [tag('')]]),
     tagged("{\"type\":\"point\", \"n\":1, \"b\":true, \"c\":{}}", O, D) ), D,
    [dict(#, [b-true, c-dict(#, []), n-1, type-"point"]),
     dict(p, [b-true, c-dict(p, []), n-1, type-"point"]),
     dict(_, [b-true, c-dict(_, []), n-1, type-"point"]), dict(point, [b-true, c-dict(#, []), n-1]),
     dict(point, [b-true, c-dict(p, []), n-1]), dict(#, [b-true, c-dict(#, []), n-1, type-"point"]),
     dict(#, [b-true, c-dict(#, []), n-1, type-"point"]),
     dict(true, [c-dict(#, []), n-1, type-"point"]),
     dict(#, [b-true, c-dict(#, []), n-1, type-"point"])]).
law(( dict("[{},{}]", [default_tag(_)], [A, B]), dict_pairs(A, T, _), dict_pairs(B, U, _), var(T),
     var(U), T \== U ), x, [x]).
law(( member(X, ["{\"t\":\"x\",\"t\":\"y\"}", "[{\"t\":\"x\"},{\"a\":{\"t\":\"z\",\"b\":1}}]",
     "{\"t\":\"A b\"}", "{\"1\":2}"]), tagged(X, [tag(t)], D) ), D,
    [dict(x, [t-"y"]), [dict(x, []), dict(#, [a-dict(z, [b-1])])], dict('A b', []), dict(#, ['1'-2])]).
law(( member(X, ["{\"a\":1,\"a\":2}", "{\"a\":{\"b\":1,\"b\":2}}", "{\"a\":1,\"a\":2"]),
     catch(dict(X, [], _), error(E, _), true) ), E,
    [duplicate_key(a), duplicate_key(b), syntax_error(json(illegal_object))]).
law(( numlist(1, 3000, L), maplist([I, K=I]>>atom_concat(k, I, K), L, Ps),
     with_output_to(string(S), json_write(current_output, json(Ps))), dict(S, [], D),
     dict_pairs(D, _, Qs), length(Qs, N), get_dict(k77, D, V) ), N-V, [3000-77]).

/* What the predicates say about their streams. */
law(( member(G, [json_read(_, _), json_read(nostream, _), json_read(1, _), json_write(_, 1),
     json_write(nostream, 1), json_write(user_output, _), json_read_dict(_, _), json_write_dict(_, 1)]),
     catch(G, error(E, _), true) ), E,
    [instantiation_error, existence_error(stream, nostream), domain_error(stream, 1),
     instantiation_error, existence_error(stream, nostream), instantiation_error, instantiation_error,
     instantiation_error]).
law(( open_string("[1, 2] {\"a\":\"b\"} 12 ", In), tmp_file(json, F), open(F, write, Out),
     stream_pair(P, In, Out), json_read(P, A), json_write(P, [x, y]), json_read_dict(P, B),
     json_write_dict(P, B), json_read(P, C), close(P), open(F, read, S), json_read(S, D),
     json_read(S, E), close(S), delete_file(F) ), [A, B, C, D, E],
    [[[1, 2], #{a:"b"}, 12, [x, y], json([a=b])]]).

/* Writing. */
text(T, Options, S) :- with_output_to(string(S), json_write(current_output, T, Options)).
text(T, S) :- text(T, [], S).
dict_text(T, Options, S) :- with_output_to(string(S), json_write_dict(current_output, T, Options)).
law(( member(T, [1, 1.5, "s", s, [], json([]), [1, 2], [[1], []], json([a=1, b-[2], c(x)]), @(true),
     @(null), #(f(x, 'A')), #("a b"), [a, json([k=json([])])], 1r3, 'null',
     123456789012345678901234567890, 1.0e100, -0.0]), text(T, S) ), S,
    ["1", "1.5", "\"s\"", "\"s\"", "[]", "{}", "[1, 2 ]", "[ [1 ],  [] ]",
     "{\"a\":1,\"b\": [2 ],\"c\":\"x\"}", "true", "null", "\"f(x,'A')\"", "\"a b\"",
     "[\"a\",  {\"k\": {}} ]", "0.3333333333333333", "\"null\"", "123456789012345678901234567890",
     "1.0e+100", "-0.0"]).
law(( member(T, [null, true, "null", [false, t], _{a:null, b:"x"}, p{b:_{}, a:[_{c:1}]}, _{}, @(true)]),
     ( catch(dict_text(T, [], S), error(S, _), true) -> true ; S = no ) ), S,
    ["null", "true", "\"null\"", "[false, \"t\" ]", "{\"a\":null,\"b\":\"x\"}",
     "{\"a\": [ {\"c\":1} ],\"b\": {}}", "{}", type_error(json_term, @(true))]).
law(( member(O, [[null(none), true(yes)], [true(1)], [null("n")]]),
     text([none, yes, 1, "n", @(null)], [serialize_unknown(true)|O], S) ), S,
    ["[null, true, 1, \"n\", \"@(null)\" ]", "[\"none\", \"yes\", 1, \"n\", null ]",
     "[\"none\", \"yes\", 1, null, \"@(null)\" ]"]).
law(( member(O, [[tag(type)], [tag('')], [tag(k)]]), dict_text(p{a:q{}, b:_{}, k:1}, O, S) ), S,
    ["{\"type\":\"p\",\"a\": {\"type\":\"q\"},\"b\": {},\"k\":1}", "{\"a\": {},\"b\": {},\"k\":1}",
     "{\"k\":\"p\",\"a\": {\"k\":\"q\"},\"b\": {},\"k\":1}"]).
law(( member(X, ["\"\\/", "</a><!b<c<", "\u007f\u0080\u00a0\u2028\u2029\ufeff", "\u00e9\u20ac"]),
     text(X, S) ), S,
    ["\"\\\"\\\\/\"", "\"<\\/a><\\u0021b<c<\"", "\"\u007F\u0080 \\u2028\\u2029﻿\"", "\"é€\""]).
law(( member(A-B, [0-11, 12-23, 24-35]), numlist(A, B, Cs), string_codes(X, Cs), text(X, S) ), S,
    ["\"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\b\\t\\n\\u000b\"",
     "\"\\f\\r\\u000e\\u000f\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\"",
     "\"\\u0018\\u0019\\u001a\\u001b\\u001c\\u001d\\u001e\\u001f !\\\"#\""]).

/* What has no room on one line is written on several. A value has its room behind the indentation, the
 * name before it does not count. */
law(( member(W, [0, 5, 9, 10, 11, 20]), text([1, [2, 3], json([a=b])], [width(W)], S) ), S,
    ["[1,  [2, 3 ],  {\"a\":\"b\"} ]",
     "[\n  1,\n  [\n    2,\n    3\n  ],\n  {\n    \"a\":\"b\"\n  }\n]",
     "[\n  1,\n  [2, 3 ],\n  {\n    \"a\":\"b\"\n  }\n]",
     "[\n  1,\n  [2, 3 ],\n  {\n    \"a\":\"b\"\n  }\n]",
     "[\n  1,\n  [2, 3 ],\n  {\n    \"a\":\"b\"\n  }\n]", "[\n  1,\n  [2, 3 ],\n  {\"a\":\"b\"}\n]"]).
law(( member(O, [[step(1)], [step(4)], [step(9)], [step(9), tab(4)], [step(8)]]),
     text(json([a=[1, [2]]]), [width(1)|O], S) ), S,
    ["{\n \"a\": [\n  1,\n  [\n   2\n  ]\n ]\n}", "{\n    \"a\": [\n\t1,\n\t[\n\t    2\n\t]\n    ]\n}",
     "{\n\t \"a\": [\n\t\t  1,\n\t\t  [\n\t\t\t   2\n\t\t  ]\n\t ]\n}",
     "{\n\t\t \"a\": [\n\t\t\t\t  1,\n\t\t\t\t   [\n\t\t\t\t\t\t   2\n\t\t\t\t  ]\n\t\t ]\n}",
     "{\n\t\"a\": [\n\t\t1,\n\t\t[\n\t\t\t2\n\t\t]\n\t]\n}"]).
law(( member(T-W, [json([abc=[1, 2]])-8, json([abc=[1, 2]])-10, json([abc=[1, 2]])-17,
     json([abc=[1, 2]])-18, ["a\nb"]-7, ["a\nb"]-6, [json([])]-3, [json([])]-4]),
     text(T, [width(W)], S) ), S,
    ["{\n  \"abc\": [1, 2 ]\n}", "{\n  \"abc\": [1, 2 ]\n}", "{\"abc\": [1, 2 ]}", "{\"abc\": [1, 2 ]}",
     "[\"a\\nb\" ]", "[\n  \"a\\nb\"\n]", "[\n  {\n  }\n]", "[ {} ]"]).
law(( member(P-T, [''-[1, 2], ab-[1, 2], ab-json([a=[]]), "  "-[1, [2]], ab-x]), member(W, [72, 1]),
     with_output_to(string(S), ( write(P), json_write(current_output, T, [width(W)]) )) ), S,
    ["[1, 2 ]", "[\n  1,\n  2\n]", "ab [1, 2 ]", "ab [\n  1,\n  2\n]", "ab {\"a\": []}",
     "ab {\n  \"a\": [\n  ]\n}", "   [1,  [2 ] ]", "   [\n  1,\n  [\n    2\n  ]\n]", "ab\"x\"",
     "ab\"x\""]).
law(( member(T, [[1, 2, 3], [1.5, 1r3, 2], [1, a, 2]]),
     member(O, [[width(0)], [width(3)], [width(3), step(8)]]), text(T, O, S) ), S,
    ["[1, 2, 3 ]", "[\n  1,\n  2,\n  3\n]", "[\n\t1,\n\t2,\n\t3\n]", "[1.5, 0.3333333333333333, 2 ]",
     "[\n  1.5,\n  0.3333333333333333,\n  2\n]", "[\n\t1.5,\n\t0.3333333333333333,\n\t2\n]",
     "[1, \"a\", 2 ]", "[\n  1,\n  \"a\",\n  2\n]", "[\n\t1,\n\t\"a\",\n\t2\n]"]).

/* What is no JSON. */
law(( member(T, [_, f(x), [f(x)], [a|b], [a|_], json(_), json(a), json([a]), json([_]), json([_=1]),
     json([f(x)=1]), json([1.5=1]), json([a=1|_]), json([a=1|b]), @(foo), a-b, {a}]),
     catch(text(T, _), error(E, _), true) ), E,
    [instantiation_error, type_error(json_term, f(x)), type_error(json_term, f(x)),
     type_error(json_term, [a|b]), type_error(json_term, [a|_]), instantiation_error,
     type_error(list, a), type_error(pair, a), type_error(pair, _), instantiation_error,
     type_error(string, f(x)), type_error(string, 1.5), instantiation_error, type_error(list, [a=1|b]),
     type_error(json_term, @(foo)), type_error(json_term, a-b), type_error(json_term, {a})]).
law(( member(T, [f(x), a-b, [f(X, X)], @(foo), json([a=f("s")]), {a, b}]),
     text(T, [serialize_unknown(true)], S), \+ sub_string(S, _, _, _, "_") ), S,
    ["\"f(x)\"", "\"a-b\"", "\"@(foo)\"", "{\"a\":\"f(\\\"s\\\")\"}", "\"{a,b}\""]).
law(( text(_, [serialize_unknown(true)], _) ), x, raises(instantiation_error)).
law(( X = [X], catch(text(X, _), error(domain_error(D, Y), _), true), X == Y ), D, [acyclic_term]).
law(( Inf is inf, NaN is nan, member(O, [[], [non_finite(null)], [non_finite(json5)]]),
     member(X, [Inf, -Inf, [1, NaN]]), ( X = -Y -> Z is -Y ; Z = X ),
     catch(text(Z, O, S), error(S0, _), S = S0) ), S,
    [domain_error(json_number, 1.0Inf), domain_error(json_number, -1.0Inf),
     domain_error(json_number, 1.5NaN), "null", "null", "[1, null ]", "Infinity", "-Infinity",
     "[1, NaN ]"]).
law(( member(O, [[width(-1)], [width(a)], [width(_)], [step(0)], [step(1.5)], [tab(0)],
     [serialize_unknown(1)], [null(_)], [tag(1)], [non_finite(x)], [width(a), null(_)],
     [null(_), width(a)]]), catch(text(f(x), O, _), error(E, _), true) ), E,
    [type_error(nonneg, -1), type_error(nonneg, a), instantiation_error,
     type_error(positive_integer, 0), type_error(positive_integer, 1.5),
     type_error(positive_integer, 0), type_error(boolean, 1), instantiation_error, type_error(atom, 1),
     type_error(oneof([error, null, json5]), x), type_error(nonneg, a), type_error(nonneg, a)]).
law(( member(Enc, [ascii, iso_latin_1, utf8, unicode_be]), tmp_file(json, F),
     setup_call_cleanup(open(F, write, S, [encoding(Enc)]),
     catch(json_write(S, ["a", "\u00e9", "\u20ac"]), error(E, _), true), close(S)),
     read_file_to_codes(F, Cs, [encoding(octet)]), delete_file(F), length(Cs, N),
     ( E = io_error(write, _) -> R = no ; R = yes ) ), Enc-N-R,
    [ascii-7-no, iso_latin_1-12-no, utf8-19-no, unicode_be-32-no]).

/* What a program adds: how a term is written, and the order of the pairs of a dict. */
:- multifile json:json_write_hook/4, json:json_dict_pairs/2.
:- dynamic hooked/1.
json:json_write_hook(T, _, _, _) :- hooked(asked), assertz(user:hooked(T)), fail.
json:json_write_hook(money(X), S, _, _) :- hooked(money), format(S, "~2f", [X]).
json:json_write_hook(X, S, _, _) :- hooked(money), integer(X), format(S, "~w.00", [X]).
json:json_write_hook(both(X), S, State, Options) :-
    hooked(money), json:json_write_hook(money(X), S, State, Options).
json:json_dict_pairs(D, Ps) :- hooked(order), dict_pairs(D, _, Qs), reverse(Qs, Ps).
with_hook(H, G) :- setup_call_cleanup(assertz(hooked(H)), once(G), retractall(hooked(_))).
law(( with_hook(money, ( text([money(3), 2, both(4), x], [serialize_unknown(true)], S),
     text(json([a=money(1)]), [width(1)], T) )) ), S-T,
    ["[3.00, 2.00, 4.00, \"x\" ]"-"{\n  \"a\":1.00\n}"]).
law(( with_hook(asked, ( catch(text([1, a, "s", 1.5, [], [x], json([k=v]), @(true), #(f(x))], _), _,
     true), findall(T, hooked(T), Ts) )) ), Ts, [[asked, 1, a, "s", 1.5, x, v, @(true), #(f(x))]]).
law(( with_hook(order, ( dict_text(_{a:1, b:_{x:1, y:2}}, [], S),
     dict_text(p{a:1, b:2}, [tag(t)], T) )) ), S-T,
    ["{\"b\": {\"y\":2,\"x\":1},\"a\":1}"-"{\"t\":\"p\",\"b\":2,\"a\":1}"]).
law(( member(T-O, [[1, [2]]-[], [1, [2]]-[width(1)], json([a=1, b=2])-[width(12)],
     json([a=1, b=2])-[width(13), step(1)]]), text(T, [indent(3)|O], S) ), S,
    ["[1,  [2 ] ]", "[\n     1,\n     [\n       2\n     ]\n   ]",
     "{\n     \"a\":1,\n     \"b\":2\n   }", "{\n    \"a\":1,\n    \"b\":2\n   }"]).

/* From and to other texts. */
law(( member(T, ['{"a":1}', "[1, \"x\"]", `[true]`, ['[', '1', ']'], '1 2', "\"x\"", '[1] x']),
     atom_json_term(T, X, []) ), X, [json([a=1]), [1, x], [@(true)], [1], 1, x, [1]]).
law(( member(T, ['{"a":null}', "[1, \"x\"]", `[true]`, '"x"']), atom_json_dict(T, X, []) ), X,
    [#{a:null}, [1, "x"], [true], "x"]).
law(( member(O, [[], [as(atom)], [as(string)], [as(codes)], [as(chars)], [as(_)],
     [width(1), as(string)]]), atom_json_term(X, json([a=[1, b]]), O) ), X,
    ['{"a": [1, "b" ]}', '{"a": [1, "b" ]}', "{\"a\": [1, \"b\" ]}", [123, 34, 97, 34, 58, 32, 91, 49,
     44, 32, 34, 98, 34, 32, 93, 125], ['{', '"', a, '"', :, ' ', '[', '1', ',', ' ', '"', b, '"', ' ',
     ']', '}'], '{"a": [1, "b" ]}', "{\n  \"a\": [\n    1,\n    \"b\"\n  ]\n}"]).
law(( member(O, [[], [as(atom)], [as(string)], [as(codes)], [as(chars)], [as(string), width(0)]]),
     atom_json_dict(X, _{a:[1, "b"]}, O) ), X,
    ['{"a": [1, "b" ]}', '{"a": [1, "b" ]}', "{\"a\": [1, \"b\" ]}", [123, 34, 97, 34, 58, 32, 91, 49,
     44, 32, 34, 98, 34, 32, 93, 125], ['{', '"', a, '"', :, ' ', '[', '1', ',', ' ', '"', b, '"', ' ',
     ']', '}'], "{\"a\": [1, \"b\" ]}"]).
law(( member(G, [atom_json_term(_, _, []), atom_json_dict(_, _, []), atom_json_term(_, 1, [as(foo)]),
     atom_json_dict(_, 1, [as(foo)]), atom_json_term('', _, []), atom_json_term('[1', _, []),
     atom_json_term(f(x), _, []), atom_json_term(_, f(x), []), atom_json_term('[1]', _, [null(_)])]),
     catch(G, error(E, _), true) ), E,
    [instantiation_error, instantiation_error, type_error(oneof([atom, string, codes, chars]), foo),
     type_error(oneof([atom, string, codes]), foo), syntax_error(json(unexpected_end_of_file)),
     syntax_error(json(illegal_array)), type_error(string, f(x)), type_error(json_term, f(x)),
     instantiation_error]).
law(( member(O-T, [[null(n)]-'[null]', [value_string_as(string)]-'"x"', [end_of_file(e)]-'',
     [value_string_as(string), null(0)]-'{"a":null,"b":"c"}']), atom_json_term(T, X, O) ), X,
    [[n], "x", e, json([a=0, b="c"])]).
law(( member(T-X, ['[1]'-[1], '{"a":1}'-json([a=1])]), atom_json_term(T, X, []) ), x, [x, x]).

/* Terms that a text can stand for. */
law(( member(T, [a, "s", 1, 1.5, _, [], [1, [b]], [a|_], [a|b], [_], json([]), json([a=1]), json([a-1]),
     json([a(1)]), json(a), json(_), json([a=_]), json(["k"=1]), json([1=2]), json([a=json([b=[c]])]),
     json([a=1|b]), _{a:1}, @(true), @(null), @(foo), true, f(x), #(a), {a}, '']),
     ( is_json_term(T) -> R = yes ; R = no ) ), R,
    [yes, yes, yes, yes, no, yes, yes, no, no, no, yes, yes, no, no, no, no, no, no, no, yes, no, no,
     yes, yes, no, yes, no, no, no, yes]).
law(( member(O, [[], [null(n(1))], [true(x), false(y)]]),
     member(T, [n(1), x, [n(1), @(null)], @(true)]),
     ( is_json_term(T, O) -> R = yes ; R = no ) ), O-T-R,
    [[]-n(1)-no, []-x-yes, []-[n(1), @(null)]-no, []- @(true)-yes, [null(n(1))]-n(1)-yes,
     [null(n(1))]-x-yes, [null(n(1))]-[n(1), @(null)]-no, [null(n(1))]- @(true)-yes,
     [true(x), false(y)]-n(1)-no, [true(x), false(y)]-x-yes, [true(x), false(y)]-[n(1), @(null)]-no,
     [true(x), false(y)]- @(true)-no]).
law(is_json_term(a, [null(_)]), x, raises(instantiation_error)).

/* One answer, and no other is looked for. */
law(( member(G, [atom_json_term('[1, 2, {"a":"b\\nc"}, "d"]', _, []),
     atom_json_dict('{"a":[1, "b", 2], "c":null}', _, []), atom_json_term(_, [1, a, json([b=2])], []),
     atom_json_dict(_, _{a:[1, "b"]}, [as(string)]), is_json_term([json([a=1]), "x"]),
     text([1, [2]], [width(2)], _), reads("[1, 2] 3", _)]), call_cleanup(G, D = yes), D == yes ), x,
    [x, x, x, x, x, x, x]).

/* Long and deep. */
nested(0, []) :- !.
nested(N, [T]) :- M is N-1, nested(M, T).
times(N, Text, S) :- length(L, N), maplist(=(Text), L), atomics_to_string(L, S).
law(( nested(20000, T), text(T, [width(0)], S), reads(S, U), T == U, string_length(S, N) ), N, [80002]).
law(( times(3000, "{\"a\":", A), times(3000, "}", B), atomics_to_string([A, "{}", B], S),
     dict(S, [], T), dict_text(T, [width(0)], U), string_length(U, N), dict(U, [], V), T == V,
     term_to_atom(T, X), atom_length(X, M) ), N-M, [21002-18003]).
law(( numlist(1, 2000, L), maplist([I, json([id=I, name=N, ok= @(true)])]>>atom_concat('n\n', I, N), L,
     T), text(T, S), reads(S, U), T == U, string_length(S, N) ), N, [81788]).

/* The library has an older name. */
law(( use_module(library(http/json), []), module_property(json_compat, exports(L)), length(L, N0),
     N is min(N0, 12), member(P, [json_read_dict/2, json_write/3, atom_json_term/3]),
     memberchk(P, L) ), N-P, [12-json_read_dict/2, 12-json_write/3, 12-atom_json_term/3]).

:- initialization(( check_laws(json_texts), halt )).
