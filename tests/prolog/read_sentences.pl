:- use_module(laws).
:- use_module(library(readln)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Words and numbers from the current input. */

/* from(+Text, :Goal, -Rest): Goal reads from Text, and Rest is what it leaves. */
:- meta_predicate from(+, 0, -).
from(Text, Goal, Rest) :-
    setup_call_cleanup(( open_string(Text, In), current_input(Before), set_input(In) ),
                       ( once(Goal), read_string(In, _, Rest) ),
                       ( set_input(Before), close(In) )).
/* A line. */
law(( member(T, ["hello world\nrest", "Hello, World.\n", "\n", "", "abc", "  a   b  \n", "what's up?\n",
     "a-b a--b\n", "\u00e9t\u00e9 \u4e2d\u6587\n", "a\tb\r\nc"]), from(T, readln(W), R) ), W-R,
    [[hello, world]-"rest", ['Hello', ',', 'World', '.']-"", []-"", [end_of_file]-"",
     [abc, end_of_file]-"", [a, b]-"", [what, '\'', s, up, ?]-"", [a, -, b, a, -, -, b]-"",
     [été, 中, 文]-"", [a, b]-"c"]).
law(( member(T, ["a b\nc", "a b", "", "\n"]), from(T, readln(W, L), R) ), W-L-R,
    [[a, b]-10-"c", [a, b]-end_of_file-"", []-end_of_file-"", []-10-""]).
law(( member(T, ["1 23 4.5 .5 5. 007\n", "3.14.15 1..2\n", "1e5 1.5E3 1a a1 a.5b\n", "-5 +6 1-2\n",
     "1_000 0x1F 0'a\n", "x_1 _y __ 1_\n", "12345678901234567890 1.23456789012\n"]),
     from(T, readln(W), _) ), W,
    [[1, 23, 4.5, 0.5, 5, '.', 7], [3.14, 0.15, 1, '.', 0.2], [1, e5, 1.5, 'E3', 1, a, a1, a, 0.5, b],
     [-, 5, +, 6, 1, -, 2], [1, '_000', 0, x1F, 0, '\'', a], [x_1, '_y', '__', 1, '_'],
     [12345678901234567890, 1.23456789012]]).
law(from("a b\nc d\ne", ( readln(A), readln(B), readln(C), readln(D) ), _), [A, B, C, D],
    [[[a, b], [c, d], [e, end_of_file], [end_of_file]]]).

/* What stands behind a backslash is no end. */
law(( member(T, ["a\\\nb\nc", "a\\ b\\\\c\n", "9\\9 \\n\n", "1.\\5\n"]), from(T, readln(W), R) ), W-R,
    [[a, b]-"c", [a, b, \, c]-"", [99, n]-"", [1.5]-""]).
law(( member(T, [`a\\.b.c`, `1\\.5.6`, `1.5.`, `.5`]), from(T, readln(W, L, `.`, _, _), R) ), W-L-R,
    [[a, '.', b, '.']-46-"c", [1.5, '.']-46-"6", [1, '.']-46-"5.", ['.']-46-"5"]).

/* The end, the characters of words, and capitals. */
law(( member(S, [_, `.!?`, `!`, `W`, `l`, ` `, `9`, ``]),
     from("Hello World_9 a1b 3.5x. Next! one", readln(W, L, S, _, _), R) ), W-L-R,
    [[hello, world_9, a1b, 3.5, x, '.', next, !, one]-end_of_file-"",
     [hello, world_9, a1b, 3, '.']-46-"5x. Next! one",
     [hello, world_9, a1b, 3.5, x, '.', next, !]-33-" one", [hello, w]-87-"orld_9 a1b 3.5x. Next! one",
     [hel]-108-"lo World_9 a1b 3.5x. Next! one", [hello]-32-"World_9 a1b 3.5x. Next! one",
     [hello, world_9]-57-" a1b 3.5x. Next! one",
     [hello, world_9, a1b, 3.5, x, '.', next, !, one]-end_of_file-""]).
law(( member(I, [_, ``, ` `, `, `, `0123456789`, `0123456789.`, `-`]),
     from("Hello, World_9 a1b 12ab 3.5x. a-b -5\n", readln(W, _, _, I, _), _) ), W,
    [[hello, ',', world_9, a1b, 12, ab, 3.5, x, '.', a, -, b, -, 5], [hello, ',', world, '_', 9, a, 1,
     b, 12, ab, 3.5, x, '.', a, -, b, -, 5], [hello, ',', world, '_', 9, a, 1, 'b ', 12, 'ab ', 3.5, x,
     '.', a, -, 'b ', -, 5], ['hello, world', '_', 9, a, 1, 'b ', 12, 'ab ', 3.5, x, '.', a, -, 'b ', -,
     5], [hello, ',', world, '_', 9, a1b, 12, ab, 3.5, x, '.', a, -, b, -, 5], [hello, ',', world, '_',
     9, a1b, 12, ab, 3.5, 'x.', a, -, b, -, 5], [hello, ',', world, '_', 9, a, 1, b, 12, ab, 3.5, x,
     '.', 'a-b', -, 5]]).
law(( member(C, [_, lowercase, uppercase, other]),
     from("Hello WORLD \u00c9t\u00c9 x1Y\n", readln(W, _, _, _, C), _),
     ( var(C) -> D = open ; D = C ) ), D-W,
    [open-[hello, world, été, x1y], lowercase-[hello, world, été, x1y],
     uppercase-['Hello', 'WORLD', 'ÉtÉ', x1Y], other-['Hello', 'WORLD', 'ÉtÉ', x1Y]]).
law(( member(T-I, [`-5 +5 -a -0x1F` - `-+0123456789`, `-1.5 .5 a.5.b` - `-.0123456789`,
     `a b\n\n` - `\n`, `'ab' "c"` - `'`]), from(T, readln(W, L, _, I, _), R) ), W-L-R,
    [[-5, 5, '-a', -31]-end_of_file-"", [-1.5, 0.5, 'a.5.b']-end_of_file-"", [a, 'b\n']-10-"\n",
     ['\'ab\'', '"', c, '"']-end_of_file-""]).
law(( from("a b\n", ( readln(W, L, S, I, C) ), _),
     ( var(S), var(I), var(C) -> R = open ; R = bound ) ), W-L-R, [[a, b]-10-open]).

/* Arguments that are given. */
law(( member(G, [readln([a, b]), readln([a]), readln([a, b], 10), readln(foo), readln([X|_])]),
     ( from("a b\n", G, _) -> R = yes ; R = no ), ( var(X) -> true ; true ) ), R,
    [yes, no, yes, no, yes]).
law(( member(I, [foo, 5]), catch(from("a b\n", readln(_, _, _, I, _), _), error(E, _), true) ), E,
    [type_error(list, foo), type_error(list, 5)]).

/* Long lines. */
law(( numlist(1, 20000, L), atomic_list_concat(L, ' word ', T), from(T, readln(W), _), length(W, N),
     nth1(39999, W, X) ), N-X, [40000-20000]).

:- initialization(( check_laws(read_sentences), halt )).
