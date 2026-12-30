:- use_module(laws).
:- use_module(library(base32)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Bytes as texts of 32 signs, and back. */
law(( member(X, ['', a, ab, abc, abcd, abcde, abcdef, 'Hello World', "Hello", 123, '\u00ff']), base32(X, Y) ), Y,
    ['', 'ME======', 'MFRA====', 'MFRGG===', 'MFRGGZA=', 'MFRGGZDF', 'MFRGGZDFMY======',
     'JBSWY3DPEBLW64TMMQ======', 'JBSWY3DP', 'GEZDG===', '74======']).
law(( member(X, ['\u0100', 'a\u20ac']), catch(base32(X, _), error(E, _), true) ), E,
    [representation_error(encoding), representation_error(encoding)]).
law(( member(P, [[256], [0'a,8364], [-1]]), catch(phrase(base32(P), _), error(E, _), true) ), E,
    [representation_error(encoding), representation_error(encoding), representation_error(encoding)]).
law(( member(Y, ['', 'ME======', 'MFRGGZA=', 'MFRGGZDF', "NBSWY3DP", 'JBSWY3DPEBLW64TMMQ======',
     'JC======', 'JB======JBSWY3DP']), base32(X, Y) ), X,
    ['', a, abcd, abcde, hello, 'Hello World', 'H', 'HHello']).
law(( member(Y, ['MFRGGZDFM', 'mfrggzdf', 'MFRGGZD1', 'M', 'ME', '========', 'M=======', 'ME=====A',
     'MFRGGZDF MFRGGZDF', 'MFRGGZ==']), ( base32(_, Y) -> R = yes ; R = no ) ), R,
    [no, no, no, no, no, no, no, no, no, no]).
law(( member(X-Y, [hello-'NBSWY3DP', "hello"-'NBSWY3DP', hello-"NBSWY3DP", hello-'NBSWY3DQ',
     1-"GE======", a-b]), ( base32(X, Y) -> R = yes ; R = no ) ), R, [yes, yes, yes, no, yes, no]).
law(( member(G, [base32(_, _), base32(f(x), _), base32(_, f(x)), base32([0'a], _)]),
     catch(G, error(E, _), true) ), E,
    [instantiation_error, type_error(atom, f(x)), type_error(atom, f(x)), type_error(atom, [97])]).
law(( phrase(base32(`Hello`), C), atom_codes(A, C), phrase(base32(P), `JBSWY3DP`),
     atom_codes(B, P) ), A-B, ['JBSWY3DP'-'Hello']).
law(( member(T, [`JBSWY3DP rest`, `JBSWY3DPE`, `JB======x`, `JB`, ``]), phrase(base32(P), T, R),
     atom_codes(A, P), atom_codes(B, R) ), A-B, ['Hello'-' rest', 'Hello'-'E', 'H'-x, ''-'JB', ''-'']).
law(( phrase(base32(`a`), C, `xy`), atom_codes(A, C) ), A, ['ME======xy']).
law(( member(P, [[a], [_], [0'a|_], [1.5]]), catch(phrase(base32(P), _), error(E, _), true) ), E,
    [type_error(evaluable, a/0), instantiation_error, instantiation_error, type_error(integer, 1.5)]).
law(( member(N, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1000, 20000]), findall(I, between(1, N, I), L0),
     maplist([X, Y]>>( Y is (X*X) mod 251 ), L0, L), phrase(base32(L), C), length(C, K),
     phrase(base32(M), C), M == L ), K,
    [0, 8, 8, 8, 8, 8, 16, 16, 16, 16, 1600, 32000]).
law(( member(G, [base32(abc, _), base32(_, 'ME======'), base32(_, 'MFRGGZDF')]),
     call_cleanup(G, D = yes) ), D, [yes, yes, yes]).

:- initialization(( check_laws(base32_texts), halt )).
