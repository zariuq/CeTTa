:- use_module(laws).
:- use_module(library(writef)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Formatted output as in C-Prolog. */

/* A backslash makes a special character, of a letter or of a decimal number below 128. */
law(( member(F, [abc, 'a\\nb', 'a\\lb', 'a\\tb', 'a\\\\b', 'a\\%b', '\\65\\066\\0671', '\\127', '\\128',
     '\\1234', '\\xb', 'a\\', "text", `codes`]), swritef(S, F) ), S,
    ["abc", "a\nb", "a\nb", "a\tb", "a\\b", "a%b", "ABC1", "\u007F", "\\128", "{4", "\\xb", "a\\",
     "text", "codes"]).
/* An argument is written, printed, quoted or displayed. */
law(( member(F-As, ['%w %q %t'-['A b', 'A b', 'A b'], '%w %q %d'-[1+'B', 1+'B', 1+'B'], '%d'-[[a, 'B']],
     '%w %d'-['$VAR'(1), '$VAR'(1)], '%n%n'-[65, b], '%r|%r|'-[ab, 3, c, 0], '%s%s'-[`ab`, [c, d]],
     'a%fb'-[]]), swritef(S, F, As) ), S,
    ["A b 'A b' 'A b'", "1+B 1+'B' +(1,'B')", "[a,'B']", "B '$VAR'(1)", "Ab", "ababab||", "abcd",
     "ab"]).
/* What is no directive, or has no argument left, stands for itself, and what is left over is not used. */
law(( member(F-As, ['100%'-[], '%x%w'-[a], '%w%w'-[a], '%r'-[a], '%c'-[a], '%5'-[a], '%5w'-[a],
     '%%w'-[a], '%w'-[a, b], '%s%w'-[abc, d], '%w'-a]), swritef(S, F, As) ), S,
    ["100%", "%xa", "a%w", "%r", "%c", "%5", "%5w", "%a", "a", "%sabc", "%w"]).
/* In a column there is at least one blank between the texts. */
law(( member(F-As, ['|%7c|%7l|%7r|'-[abc, abc, abc], '|%8c|%2l|%2r|'-[abc, abc, abc], '%2c|'-[abc],
     '%5l|'-["s"], '%5r|'-['$VAR'(1)], '%5c|'-['A b']]), swritef(S, F, As) ), S,
    ["|  abc  |abc    |    abc|", "|   abc  |abc | abc|", " abc |", "s    |", "    B|", " A b |"]).
law(( with_output_to(string(S), ( write(x), writef('a%w'), writef('b%w', [1]) )) ), S, ["xa%wb1"]).
law(( member(G, [swritef(_, '%r', [a, b]), swritef(_, '%s', [_])]), catch(G, error(E, _), true) ), E,
    [type_error(evaluable, b/0), instantiation_error]).
law(( ( swritef("a1", 'a%w', [1]) -> A = yes ; A = no ),
     ( swritef(a1, 'a%w', [1]) -> B = yes ; B = no ) ), A-B, [yes-no]).
law(( member(G, [swritef(_, 'a\\n%w%5c', [1, 2]), swritef(_, abc)]), call_cleanup(G, D = yes),
     D == yes ), x, [x, x]).

:- initialization(( check_laws(old_formats), halt )).
