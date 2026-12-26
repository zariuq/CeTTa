:- use_module(laws).
:- use_module(library(ctypes)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Kinds of characters, as predicates on their codes. */

/* The codes from the end of a file up to 255, as ranges. */
kind(K) :- member(K, [is_alnum, is_alpha, is_ascii, is_cntrl, is_csym, is_csymf, is_digit, is_endfile, is_endline, is_graph, is_lower, is_newline, is_newpage, is_period, is_print, is_punct, is_quote, is_space, is_upper, is_white]).
ranges([], []).
ranges([X|Xs], [X-Y|Rs]) :- run(Xs, X, Y, Rest), ranges(Rest, Rs).
run([Y|Ys], X, Z, R) :- Y =:= X+1, !, run(Ys, Y, Z, R).
run(Ys, X, X, Ys).
law(( kind(K), findall(C, ( between(-1, 255, C), call(K, C) ), Cs), ranges(Cs, Rs) ), K-Rs,
    [is_alnum-[48-57, 65-90, 97-122, 170-170, 178-179, 181-181, 185-186, 188-190, 192-214, 216-246,
     248-255], is_alpha-[65-90, 97-122, 170-170, 181-181, 186-186, 192-214, 216-246, 248-255],
     is_ascii-[0-127], is_cntrl-[0-31, 127-159, 173-173], is_csym-[48-57, 65-90, 95-95, 97-122],
     is_csymf-[65-90, 95-95, 97-122], is_digit-[48-57], is_endfile-[-1- -1],
     is_endline-[10-13, 133-133], is_graph-[33-126, 161-172, 174-255],
     is_lower-[97-122, 170-170, 181-181, 186-186, 223-246, 248-255], is_newline-[10-10],
     is_newpage-[12-12], is_period-[33-33, 46-46, 63-63], is_print-[33-126, 161-172, 174-255],
     is_punct-[33-47, 58-64, 91-96, 123-126, 161-169, 171-172, 174-177, 180-180, 182-184, 187-187,
     191-191, 215-215, 247-247], is_quote-[34-34, 39-39, 96-96, 171-171, 187-187],
     is_space-[9-13, 32-32, 133-133, 160-160], is_upper-[65-90, 192-214, 216-222],
     is_white-[9-9, 32-32, 160-160]]).
law(( member(X, [a, 'A', '1', "a"]), findall(K,
     ( member(K, [is_alnum, is_digit, is_upper]), call(K, X) ), Ks) ), Ks,
    [[is_alnum], [is_alnum, is_upper], [is_alnum, is_digit], [is_alnum]]).
law(( member(X, [1.5, f(x), ab, 1114112, []]), catch(is_alnum(X), error(E, _), true) ), E,
    [type_error(character, 1.5), type_error(character, f(x)), type_error(character, ab),
     type_error(character_code, 1114112), type_error(character, [])]).
law(is_paren(A, B), A-B, [40-41, 91-93, 123-125]).
law(is_paren(X, 0']), X, [91]).

/* Digits with their weights. */
law(( member(B, [2, 10, 16]), findall(C-W, ( between(0, 127, C), is_digit(C, B, W) ), L) ), L,
    [[48-0, 49-1], [48-0, 49-1, 50-2, 51-3, 52-4, 53-5, 54-6, 55-7, 56-8, 57-9], [48-0, 49-1, 50-2,
     51-3, 52-4, 53-5, 54-6, 55-7, 56-8, 57-9, 65-10, 66-11, 67-12, 68-13, 69-14, 70-15, 97-10, 98-11,
     99-12, 100-13, 101-14, 102-15]]).
law(( member(C-B, [0'z-36, 0'Z-36, 0'8-8, 0'7-8, 0'1-1, 0'a-37, '5'-10]),
     ( is_digit(C, B, W) -> true ; W = no ) ), W, [35, 35, no, 7, no, no, 5]).
law(( is_digit(X, 16, 11) ; is_digit(X, 10, 5) ; is_digit(X, 10, 10) ), X, [98, 53]).
law(is_digit(C, 3, W), C-W, [48-0, 49-1, 50-2]).

/* The cases of letters. */
law(( member(X, [0'a, 0'A, 0'1, 0xe9, 0xc9, 0xdf, 0x3b1, 0x391, 0x130]), to_lower(X, L),
     to_upper(X, U) ), [X, L, U],
    [[97, 97, 65], [65, 97, 65], [49, 49, 49], [233, 233, 201], [201, 233, 201], [223, 223, 223],
     [945, 945, 913], [913, 945, 913], [304, 105, 304]]).
law(( member(X, [0'a, 0'A, 0'1, 0xe9, 0xc9]), to_lower(U, X), to_upper(L, X) ), [X, U, L],
    [[97, 65, 97], [65, 65, 97], [49, 49, 49], [233, 201, 233], [201, 201, 233]]).
law(( member(X, [0'a, 0'A, 0'1, 0xe9, 0xc9]), ( upper_lower(X, L) -> true ; L = no ),
     ( upper_lower(U, X) -> true ; U = no ) ), [X, L, U],
    [[97, no, 65], [65, 97, no], [49, no, no], [233, no, 201], [201, 233, no]]).
law(( member(G, [to_lower(-1, _), to_upper(-1, _), upper_lower(-1, _)]),
     catch(G, error(E, _), true) ), E,
    [type_error(character_code, -1), type_error(character_code, -1), type_error(character_code, -1)]).
law(( member(G, [is_alnum(0'a), is_endfile(-1), is_paren(0'(, _), to_lower(0'A, _), to_upper(0'a, _),
     upper_lower(0'A, _), is_digit(0'5, 10, _)]), call_cleanup(G, D = yes), D == yes ), x,
    [x, x, x, x, x, x, x]).

:- initialization(( check_laws(character_kinds), halt )).
