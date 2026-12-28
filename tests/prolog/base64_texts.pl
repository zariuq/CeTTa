:- use_module(laws).
:- use_module(library(base64)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Bytes as texts of 64 signs, and back. */

/* Texts. In base64/2 a character is a byte, the others write UTF-8. */
law(( member(X, ['', a, ab, abc, abcd, 'Hello World', "Hello", `Hi`, ['H', i], '\u00e9', '\u00ff\u00fe',
     "a\000\b"]), base64(X, Y) ), Y,
    ['', 'YQ==', 'YWI=', 'YWJj', 'YWJjZA==', 'SGVsbG8gV29ybGQ=', 'SGVsbG8=', 'SGk=', 'SGk=', '6Q==',
     '//4=', 'YQBi']).
law(( member(X, ['', a, '\u00e9', '\u20ac', '\u00ff\u00fe', "a?>"]), base64url(X, Y) ), Y,
    ['', 'YQ==', 'w6k=', '4oKs', 'w7_Dvg==', 'YT8-']).
law(( member(Y, ['', 'YQ==', "YWI=", `YWJj`, 'YWJjZA==', '6Q==', 'YQ==YQ==', 'YR==']),
     base64(X, Y) ), X, ['', a, ab, abc, abcd, é, aa, a]).
law(( member(Y, ['4oKs', '__--', '//++', "5pel5pys", 'w6k=', 'ww==']), base64url(X, Y) ), X,
    [€, 'ÿÿ¾', 'ÿÿ¾', 日本, é, 'Ã']).
law(( member(X-Y, [a-'YQ==', b-'YQ==', "a"-'YQ==', a-"YQ=="]),
     ( base64(X, Y) -> R = yes ; R = no ) ), R, [yes, no, yes, yes]).
law(( member(Y, ['YQ', 'YQ=', 'Y', 'YQ==\n', 'YWJjYQ']),
     ( base64(_, Y) -> R = yes ; base64url(_, Y) -> R = url ; R = no ) ), R, [no, no, no, no, no]).
law(( member(Y, ['Y Q==', '\nYQ==', '!!!!', 'YQ=a', '====', 'a===', '__--', 'AB!?', 'A!==',
     'YQ==!!!!']), catch(base64(_, Y), error(E, _), true) ), E,
    [syntax_error(base64_char(_, 32)), syntax_error(base64_char(_, 10)),
     syntax_error(base64_char(_, 33)), syntax_error(base64_char(_, 61)),
     syntax_error(base64_char(_, 61)), syntax_error(base64_char(_, 61)),
     syntax_error(base64_char(_, 95)), syntax_error(base64_char(_, 33)),
     syntax_error(base64_char(_, 33)), syntax_error(base64_char(_, 33))]).
law(( member(G, [base64(12, _), base64(f(x), _), base64(_, 12), base64(_, _), base64([a|_], _),
     base64([a, 1], _), base64('\u20ac', _), base64url(_, _)]), catch(G, error(E, _), true) ), E,
    [type_error(string, 12), type_error(string, f(x)), type_error(string, 12), instantiation_error,
     instantiation_error, type_error(character, 1), representation_error(encoding),
     instantiation_error]).

/* Options. */
law(( member(O, [[], [as(atom)], [as(string)], [padding(false)], [charset(classic)], [charset(url)],
     [charset(url), padding(false)], [charset(openbsd)], [encoding(iso_latin_1)], [encoding(octet)],
     [encoding(utf16be)], [padding=false], [as(atom), as(string)], [foo]]),
     base64_encoded("a?>\u00e9", Y, O) ), Y,
    ["YT8+w6k=", 'YT8+w6k=', "YT8+w6k=", "YT8+w6k", "YT8+w6k=", "YT8-w6k=", "YT8-w6k", "WR68u4i=",
     "YT8+6Q==", "YT8+6Q==", "AGEAPwA+AOk=", "YT8+w6k", 'YT8+w6k=', "YT8+w6k="]).
law(( member(Y-O, ["YQ=="-[], "YQ=="-[as(atom)], "YQ"-[padding(false)], "YWI"-[padding(false)],
     "YT8-w6k"-[charset(url), padding(false)], "YT8+w6k="-[charset(url)], "WR68u4i="-[charset(openbsd)],
     "YT8+6Q=="-[encoding(iso_latin_1)], "AGEAPwA+AOk="-[encoding(utf16be)]]),
     base64_encoded(X, Y, O) ), X, ["a", a, "a", "ab", "a?>é", "a?>é", "a?>é", "a?>é", "a?>é"]).
law(( member(Y-O, ["YQ"-[], "YQ=="-[padding(true)], "Y"-[padding(false)], "YQ"-[charset(foo)],
     "YQ"-[padding(foo)]]), ( base64_encoded(_, Y, O) -> R = yes ; R = no ) ), R,
    [no, yes, no, no, no]).
law(( member(G, [base64_encoded(a, _, [as(codes)]), base64_encoded(_, "YQ==", [as(foo)]),
     base64_encoded(a, _, [encoding(foo)]), base64_encoded(a, _, [encoding(_)]),
     base64_encoded(_, "YQ==", [padding(false)]), base64_encoded(_, "YT8-", []),
     base64_encoded(_, _, [])]), catch(G, error(E, _), true) ), E,
    [type_error(oneof([atom, string]), codes), type_error(oneof([atom, string]), foo),
     domain_error(encoding, foo), instantiation_error, syntax_error(base64_char(_, 61)),
     syntax_error(base64_char(_, 45)), instantiation_error]).

/* Lists of bytes and codes, and what is left behind them. */
law(( member(X, [[], `a`, `ab`, `abc`, `abcd`, [0, 255, 254]]), phrase(base64(X), A),
     phrase(base64url(X), B), phrase(base64_encoded(X, [padding(false)]), C),
     maplist([Cs, S]>>string_codes(S, Cs), [A, B, C], Ss) ), Ss,
    [["", "", ""], ["YQ==", "YQ", "YQ"], ["YWI=", "YWI", "YWI"], ["YWJj", "YWJj", "YWJj"],
     ["YWJjZA==", "YWJjZA", "YWJjZA"], ["AP/+", "AP_-", "AP/+"]]).
law(( member(Y, [`YQ==`, `YWJj`, `YWJjY`, `YWJjYQ==x`, `!`, []]), phrase(base64(X), Y, R),
     string_codes(T, R) ), X-T,
    [[97]-"", [97, 98, 99]-"", [97, 98, 99]-"Y", [97, 98, 99, 97]-"x", []-"!", []-""]).
law(( member(Y, [`YQ`, `YWI`, `YWJjZA`, `Y`]), phrase(base64url(X), Y, R), string_codes(T, R) ), X-T,
    [[97]-"", [97, 98]-"", [97, 98, 99, 100]-"", []-"Y"]).
law(( member(Y, [`YQ== rest`, ` YQ==`, `Y!`]),
     catch(phrase(base64url(_), Y, _), error(E, _), true) ), E,
    [syntax_error(base64_char(_, 61)), syntax_error(base64_char(_, 32)),
     syntax_error(base64_char(_, 33))]).
law(( phrase(base64(`a`), `YQ==x`, R) ), R, [[120]]).

/* All bytes and long texts come back. */
law(( numlist(0, 255, Bs), string_codes(S, Bs), member(C, [classic, url, openbsd]),
     member(P, [true, false]), O = [charset(C), padding(P), encoding(octet)], base64_encoded(S, Y, O),
     base64_encoded(T, Y, O), S == T, string_length(Y, N) ), C-P-N,
    [classic-true-344, classic-false-342, url-true-344, url-false-342, openbsd-true-344,
     openbsd-false-342]).
law(( findall(B, ( between(1, 50000, I), B is (I*7919) mod 256 ), Bs), string_codes(S, Bs),
     base64(S, Y), base64(A, Y), atom_string(A, T), S == T, atom_length(Y, N) ), N, [66668]).
law(( member(G, [base64(abc, _), base64(_, 'YWI='), base64url(a, _),
     base64_encoded(_, "YQ", [padding(false)]), phrase(base64(`ab`), _), phrase(base64(_), `YQ==`)]),
     call_cleanup(G, D = yes), D == yes ), x, [x, x, x, x, x, x]).

:- initialization(( check_laws(base64_texts), halt )).
