% What a text says: which term it is, or what is wrong with it and where, and what the
% options of reading add.
:- use_module(laws).
:- use_module(library(filesex)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.

% What reading says about texts with mistakes is not shown.
user:message_hook(_, Kind, _) :- memberchk(Kind, [error, warning]).

% The term of a text, or its error and how many characters are before it.
read_as(Text, Read) :-
    catch(term_to_atom(T, Text), error(syntax_error(E), string(_, N)), T = E/N),
    ( nonvar(N) -> Read = T ; Read = is(T) ).
% The same with the term written without operators.
shape(Text, Read) :- shape(user, Text, Read).
shape(Module, Text, Read) :-
    catch(term_string(T, Text, [module(Module)]), error(syntax_error(E), string(_, N)), T = E/N),
    ( nonvar(N) -> Read = T ; format(string(Read), "~W", [T, [quoted(true), ignore_ops(true)]]) ).
% The same for a term in a stream, with one before it and one behind it: the place is
% line, column and character. The term behind must still be there.
streamed(Text, Read) :-
    atomics_to_string(["z.\n", Text, " . y. "], All),
    setup_call_cleanup(open_string(All, S), ( read(S, _), read_next(S, Read) ), close(S)).
read_next(S, Read) :-
    catch(read(S, T), error(syntax_error(E), stream(S, L, C, N)), T = E/L/C/N),
    ( nonvar(N) -> read(S, Y), ( Y == y -> Read = T ; Read = T-Y ) ; Read = is(T) ).

% Where an operator is missing, the place is behind the first of the two terms.
law((member(T, ["a b", "a   b", "a\t\tb", "a\n\n  b", "a % c\n  b", "a /* d */ b", "  a b", "a b c",
     "X=1a 2", "f(a b)", "f(a,b c)", "[a|b c]", "{a b}", "'a  b' c", "\"a\\n  b\" c", "1 2",
     "a foo(b)"]), read_as(T, R)), R,
    [operator_expected/1, operator_expected/3, operator_expected/2, operator_expected/4,
     operator_expected/7, operator_expected/9, operator_expected/1, operator_expected/1,
     operator_expected/2, operator_expected/3, operator_expected/5, operator_expected/4,
     operator_expected/2, operator_expected/6, operator_expected/8, is(12), operator_expected/1]).
law((member(T, ["a b", "a   b", "a\t\tb", "a\n\n  b", "a % c\n  b", "a /* d */ b", "a/* x\n y */ b",
     "  a b", "a b c", "X=1a 2", "f(a b)", "f(a,b c)", "[a|b c]", "'a  b' c", "a\n\n\t\tb"]),
     streamed(T, R)), T-R,
    ["a b"-operator_expected/2/2/4, "a   b"-operator_expected/2/4/6, "a\t\tb"-operator_expected/2/16/5,
     "a\n\n  b"-operator_expected/4/1/7, "a % c\n  b"-operator_expected/3/1/10,
     "a /* d */ b"-operator_expected/2/10/12, "a/* x\n y */ b"-operator_expected/3/5/14,
     "  a b"-operator_expected/2/4/6, "a b c"-operator_expected/2/2/4, "X=1a 2"-operator_expected/2/3/5,
     "f(a b)"-operator_expected/2/4/6, "f(a,b c)"-operator_expected/2/6/8,
     "[a|b c]"-operator_expected/2/5/7, "'a  b' c"-operator_expected/2/7/9,
     "a\n\n\t\tb"-operator_expected/4/8/7]).
% Texts that end too early.
law((member(T, ["foo(X, Y", "f(a", "f(a,", "[a,b", "(a,b", "{a,b", "X = {a", "a = ", "- - ", "\\+",
     "a:- ", "f(", "(", "[", "{", "(- ", "[- ", "x = (a ; "]), read_as(T, R)), T-R,
    ["foo(X, Y"-operator_expected/8, "f(a"-operator_expected/3, "f(a,"-end_of_clause/4,
     "[a,b"-operator_expected/4, "(a,b"-operator_expected/4, "{a,b"-operator_expected/4,
     "X = {a"-operator_expected/6, "a = "-operator_balance/3, "- - "-is(- (-)), "\\+"-is(\+),
     "a:- "-operator_balance/3, "f("-end_of_clause/2, "("-end_of_clause/1, "["-end_of_clause/1,
     "{"-end_of_clause/1, "(- "-end_of_clause/2, "[- "-end_of_clause/2, "x = (a ; "-end_of_clause/8]).
law((member(T, ["foo(X, Y", "f(a", "[a,b", "(a,b", "a = ", "f(", "(- "]), streamed(T, R)), T-R,
    ["foo(X, Y"-operator_expected/2/9/11, "f(a"-operator_expected/2/4/6, "[a,b"-operator_expected/2/5/7,
     "(a,b"-operator_expected/2/5/7, "a = "-operator_balance/2/5/7, "f("-end_of_clause/2/3/5,
     "(- "-end_of_clause/2/4/6]).
law((member(T, ["", " ", "%", "% c", "/* c */", ".", " . ", "a.", "a. ", "a. b", "a . b c", "a b. c"]),
     read_as(T, R)), T-R,
    [""-end_of_string/0, " "-end_of_string/0, "%"-end_of_string/0, "% c"-end_of_string/0,
     "/* c */"-end_of_string/0, "."-end_of_clause/0, " . "-end_of_clause/0, "a."-is(a), "a. "-is(a),
     "a. b"-is(a), "a . b c"-is(a), "a b. c"-operator_expected/1]).
% Closing brackets that nothing has opened, and such as do not fit.
law((member(T, [")", " )", "a)", "f(a))", "a]", "a:-)", "(a ; ]", "(a , ]", "[a ; )", "[a ; }",
     "{a ; )", "f(a ; ]"]), read_as(T, R)), T-R,
    [")"-cannot_start_term/0, " )"-cannot_start_term/0, "a)"-cannot_start_term/0,
     "f(a))"-cannot_start_term/3, "a]"-cannot_start_term/0, "a:-)"-cannot_start_term/2,
     "(a ; ]"-cannot_start_term/4, "(a , ]"-cannot_start_term/4, "[a ; )"-cannot_start_term/4,
     "[a ; }"-cannot_start_term/4, "{a ; )"-cannot_start_term/4, "f(a ; ]"-cannot_start_term/5]).
law((member(T, [")", "\n\n )", "a)", "a]", "(a ; ]", "f(a ; ]"]), streamed(T, R)), T-R,
    [")"-cannot_start_term/2/0/3, "\n\n )"-cannot_start_term/4/1/6, "a)"-cannot_start_term/2/1/3,
     "a]"-cannot_start_term/2/1/3, "(a ; ]"-cannot_start_term/2/5/7,
     "f(a ; ]"-cannot_start_term/2/6/8]).
% Commas and bars.
law((member(T, ["f(a,,b)", "f(,a)", "a , , b", "(,)", "[a|b|c]", "[a|b,c]", "[a|]", "(a|b|)", "f(|)",
     "[a, | b]", "[a | | b]", "f(a, | b)", "| a", ", a", "a , ", "a | "]), read_as(T, R)), T-R,
    ["f(a,,b)"-quoted_punctuation/3, "f(,a)"-quoted_punctuation/1, "a , , b"-quoted_punctuation/3,
     "(,)"-quoted_punctuation/0, "[a|b|c]"-list_rest/3, "[a|b,c]"-list_rest/3,
     "[a|]"-cannot_start_term/2, "(a|b|)"-operator_balance/4, "f(|)"-quoted_punctuation/1,
     "[a, | b]"-quoted_punctuation/3, "[a | | b]"-quoted_punctuation/4,
     "f(a, | b)"-quoted_punctuation/4, "| a"-quoted_punctuation/0, ", a"-quoted_punctuation/0,
     "a , "-punct(',', '.')/3, "a | "-operator_balance/3]).
law((member(T, ["f(a,,b)", "f(,a)", "a , , b", "[a|b|c]", "[a|]", "| a", ", a"]), streamed(T, R)), T-R,
    ["f(a,,b)"-quoted_punctuation/2/4/6, "f(,a)"-quoted_punctuation/2/2/4,
     "a , , b"-quoted_punctuation/2/4/6, "[a|b|c]"-list_rest/2/4/6, "[a|]"-cannot_start_term/2/3/5,
     "| a"-quoted_punctuation/2/0/3, ", a"-quoted_punctuation/2/0/3]).
% Operators that do not go together.
law((member(T, ["a = b = c", "a = b + c = d", "- a = b = c", "a:b = c = d", "a :- b, c :- d", ":- :- a",
     "a :- b :- c", "a = :- b", "(a = b = c)", "[a = b = c, d]", "a --> b --> c", "a , b is c is d",
     ":- dynamic :- a", "dynamic a = b :- c"]), read_as(T, R)), T-R,
    ["a = b = c"-operator_clash/2, "a = b + c = d"-operator_clash/2, "- a = b = c"-operator_clash/4,
     "a:b = c = d"-operator_clash/4, "a :- b, c :- d"-operator_clash/3, ":- :- a"-operator_clash/1,
     "a :- b :- c"-operator_clash/3, "a = :- b"-operator_clash/2, "(a = b = c)"-operator_clash/3,
     "[a = b = c, d]"-operator_clash/3, "a --> b --> c"-operator_clash/4,
     "a , b is c is d"-operator_clash/7, ":- dynamic :- a"-operator_clash/9,
     "dynamic a = b :- c"-is((dynamic a=b:-c))]).
law((member(T, ["a = b = c", "a\n= b\n= c", "a :- b :- c", "p :- a = b = c", "a --> b --> c"]),
     streamed(T, R)), T-R,
    ["a = b = c"-operator_clash/2/3/5, "a\n= b\n= c"-operator_clash/3/0/5,
     "a :- b :- c"-operator_clash/2/4/6, "p :- a = b = c"-operator_clash/2/8/10,
     "a --> b --> c"-operator_clash/2/5/7]).

% Quoted texts: escapes, line ends and ends that are missing.
law((member(T, ["'\\q'", "x = 'a\\qb'", "\"\\xg\\\"", "x = 'a\\xzz\\b'", "x = 'a\\x110000\\b'",
     "x = 'a\\u12'", "x = 'a\\9b'", "x = 'a\\777777777\\b'", "0'\\q", "x = 0'\\q", "'a\\qb' c"]),
     read_as(T, R)), T-R,
    ["'\\q'"-undefined_char_escape(q)/1, "x = 'a\\qb'"-undefined_char_escape(q)/6,
     "\"\\xg\\\""-end_of_file_in_quoted('"')/0, "x = 'a\\xzz\\b'"-undefined_char_escape(x)/6,
     "x = 'a\\x110000\\b'"-'Illegal character code'/7, "x = 'a\\u12'"-'Illegal \\u or \\U sequence'/6,
     "x = 'a\\9b'"-undefined_char_escape('9')/6, "x = 'a\\777777777\\b'"-'Illegal character code'/6,
     "0'\\q"-illegal_number/0, "x = 0'\\q"-illegal_number/3, "'a\\qb' c"-undefined_char_escape(q)/2]).
law((member(T, ["'\\q'", "x = 'a\\qb'", "\"\\xg\\\"", "x = 'a\\u12'", "0'\\q", "a =\n   0'\\q",
     "a = 'x\n\\q'"]), streamed(T, R)), T-R,
    ["'\\q'"-undefined_char_escape(q)/2/2/4, "x = 'a\\qb'"-undefined_char_escape(q)/2/7/9,
     "\"\\xg\\\""-(end_of_file_in_quoted('"')/2/0/3-end_of_file),
     "x = 'a\\u12'"-'Illegal \\u or \\U sequence'/2/7/9, "0'\\q"-illegal_number/2/0/3,
     "a =\n   0'\\q"-illegal_number/3/2/9, "a = 'x\n\\q'"-undefined_char_escape(q)/3/0/10]).
law((member(T, ["'q", "a 'q", "\"abc", "x = 'abc", "x = \"abc\nd", "x = `abc", "/* x", "a /* x",
     "x = /* abc\n d", "a b 'c", "a b /* c", "a(b /* c */ d"]), read_as(T, R)), T-R,
    ["'q"-end_of_file_in_quoted('\'')/0, "a 'q"-end_of_file_in_quoted('\'')/2,
     "\"abc"-end_of_file_in_quoted('"')/0, "x = 'abc"-end_of_file_in_quoted('\'')/4,
     "x = \"abc\nd"-end_of_file_in_quoted('"')/4, "x = `abc"-end_of_file_in_quoted('`')/4,
     "/* x"-end_of_file_in_block_comment/0, "a /* x"-end_of_file_in_block_comment/2,
     "x = /* abc\n d"-end_of_file_in_block_comment/4, "a b 'c"-end_of_file_in_quoted('\'')/4,
     "a b /* c"-end_of_file_in_block_comment/4, "a(b /* c */ d"-operator_expected/11]).
law((member(T, ["'a\\\nb'", "'a\\z'", "'a\\e'", "'\\x41\\\\u0042\\101\\'", "'a''b'", "\"a\"\"b\"",
     "`a``b`", "'\\s'", "'a\\cb'", "'a\\c  \n  b'", "'a\\\r\nb'", "'a\\\rb'", "'a\r\nb'"]), read_as(T, R)), T-R,
    ["'a\\\nb'"-is(ab), "'a\\z'"-undefined_char_escape(z)/2, "'a\\e'"-is('a\u001B'),
     "'\\x41\\\\u0042\\101\\'"-is('ABA'), "'a''b'"-is('a\'b'), "\"a\"\"b\""-is("a\"b"),
     "`a``b`"-is([97, 96, 98]), "'\\s'"-is(' '), "'a\\cb'"-is(ab), "'a\\c  \n  b'"-is(ab),
     "'a\\\r\nb'"-is(ab), "'a\\\rb'"-is(ab), "'a\r\nb'"-is('a\r\nb')]).
% In a stream all that is left belongs to a text whose end is missing.
unfinished(Text, Read) :-
    string_concat("z.\n", Text, All),
    setup_call_cleanup(open_string(All, S), ( read(S, _), read_last(S, Read) ), close(S)).
read_last(S, Read) :-
    catch(read(S, T), error(syntax_error(E), stream(S, L, C, N)), T = E/L/C/N), read(S, Y), Read = T-Y.
law((member(T, ["a 'b. c. ", "a =\n 'abc", "a = \"b. ", "a = `b", "a b 'c", "a", "a b", "f(a. ", "foo",
     "a /* b. ", "/* a. b. "]), unfinished(T, R)), T-R,
    ["a 'b. c. "-(end_of_file_in_quoted('\'')/2/2/5-end_of_file),
     "a =\n 'abc"-(end_of_file_in_quoted('\'')/3/1/8-end_of_file),
     "a = \"b. "-(end_of_file_in_quoted('"')/2/4/7-end_of_file),
     "a = `b"-(end_of_file_in_quoted('`')/2/4/7-end_of_file),
     "a b 'c"-(end_of_file_in_quoted('\'')/2/4/7-end_of_file), "a"-(end_of_file/2/1/3-end_of_file),
     "a b"-(end_of_file/2/3/5-end_of_file), "f(a. "-(operator_expected/2/3/5-end_of_file),
     "foo"-(end_of_file/2/3/5-end_of_file), "a /* b. "-(end_of_file_in_block_comment/2/2/5-end_of_file),
     "/* a. b. "-(end_of_file_in_block_comment/2/0/3-end_of_file)]).

% Codes of characters.
law((member(T, ["0'a", "0'''", "0''", "0' ", "0'\\n", "0'\\x41\\", "0'\\\\", "0'ab", "[0'a,0'b]",
     "0'\\u0041", "a = 0'ab", "0'\"", "0'`"]), read_as(T, R)), T-R,
    ["0'a"-is(97), "0'''"-is(39), "0''"-is(39), "0' "-is(32), "0'\\n"-is(10), "0'\\x41\\"-is(65),
     "0'\\\\"-is(92), "0'ab"-operator_expected/2, "[0'a,0'b]"-is([97, 98]), "0'\\u0041"-is(65),
     "a = 0'ab"-operator_expected/6, "0'\""-is(34), "0'`"-is(96)]).

% Numbers. Digits in groups go on behind `_` and layout.
law((member(T, ["1_ /* c */ 3", "1_\n3", "1_\t \n 3", "1_", "1_ ", "f(1_ , 2)", "[1_|a]", "1_a", "1_ a",
     "1_000_", "1_000_ 1", "1_000_000", "16'ff_ ff", "0b1_ 01", "0b1 01", "0o7_ 7", "1.5_5", "1.5 5",
     "1_0r3", "1_0 r3", "1e1_0", "1_%", "X=1_ %c\n%d\n 3", "1_ - 3"]), read_as(T, R)), T-R,
    ["1_ /* c */ 3"-is(13), "1_\n3"-is(13), "1_\t \n 3"-is(13), "1_"-operator_expected/0,
     "1_ "-operator_expected/0, "f(1_ , 2)"-operator_expected/2, "[1_|a]"-operator_expected/1,
     "1_a"-operator_expected/0, "1_ a"-operator_expected/0, "1_000_"-operator_expected/4,
     "1_000_ 1"-is(10001), "1_000_000"-is(1000000), "16'ff_ ff"-is(65535), "0b1_ 01"-is(5),
     "0b1 01"-is(5), "0o7_ 7"-is(63), "1.5_5"-operator_expected/2, "1.5 5"-operator_expected/3,
     "1_0r3"-is(10r3), "1_0 r3"-operator_expected/3, "1e1_0"-operator_expected/2,
     "1_%"-operator_expected/0, "X=1_ %c\n%d\n 3"-is(_=13), "1_ - 3"-operator_expected/0]).
law((member(T, ["1_", "1_ ", "1_ 2", "1_2", "1 2", " 1_2", "1_2 ", "1_/**/2", "1_a"]),
     atom_codes(T, Cs), catch(number_codes(N, Cs), error(E, _), N = E)), T-N,
    ["1_"-syntax_error(illegal_number), "1_ "-syntax_error(illegal_number), "1_ 2"-12, "1_2"-12,
     "1 2"-12, " 1_2"-12, "1_2 "-syntax_error(illegal_number), "1_/**/2"-syntax_error(illegal_number),
     "1_a"-syntax_error(illegal_number)]).
law((member(T, ['1_', '1_ ', '1_ 2', '1_2', '1 2', ' 1_2', '1_2 ', '1_/**/2', '1_a', '0x1F', '0''a',
     '1r3', '1.0Inf', '-1', '- 1', '+1', '0b12']), ( atom_number(T, N) -> true ; N = no )), T-N,
    ['1_'-no, '1_ '-no, '1_ 2'-12, '1_2'-12, '1 2'-12, ' 1_2'-no, '1_2 '-no, '1_/**/2'-no, '1_a'-no,
     '0x1F'-31, '0\'a'-97, '1r3'-1r3, '1.0Inf'-1.0Inf, '-1'- -1, '- 1'-no, '+1'-1, '0b12'-no]).
law((member(T, ["0x", "0xg", "0b2", "0o9", "0x_", "0xf_g", "1.5e", "1.5e+", "1e", "1e10", "1E5",
     "1.0Inf", "1.5NaN", "2r3", "2r", "1r 3", "00x1", "0X1", "37'a", "36'z", "1'0", "2'2", "1r0",
     "a = 1r0", "1R3"]), read_as(T, R)), T-R,
    ["0x"-illegal_number/0, "0xg"-illegal_number/0, "0b2"-illegal_number/0, "0o9"-illegal_number/0,
     "0x_"-illegal_number/0, "0xf_g"-operator_expected/2, "1.5e"-operator_expected/2,
     "1.5e+"-operator_expected/2, "1e"-operator_expected/0, "1e10"-is(1.0e+10), "1E5"-is(1.0e+05),
     "1.0Inf"-is(1.0Inf), "1.5NaN"-is(1.5NaN), "2r3"-is(2r3), "2r"-operator_expected/0,
     "1r 3"-operator_expected/0, "00x1"-operator_expected/1, "0X1"-operator_expected/0,
     "37'a"-end_of_file_in_quoted('\'')/2, "36'z"-is(35), "1'0"-end_of_file_in_quoted('\'')/1,
     "2'2"-end_of_file_in_quoted('\'')/1, "1r0"-illegal_number/0, "a = 1r0"-illegal_number/3,
     "1R3"-operator_expected/0]).
law((member(T, ["-1", "- 1", "-(1)", "a-1", "a - 1", "a -1", "[-1]", "- - 1", "-(-(1))", "+1", "+ 1",
     "-a", "1 -1", "f(-1)", "-1^2", "- 1^2", "-(1)^2"]), shape(T, R)), T-R,
    ["-1"-"-1", "- 1"-"-(1)", "-(1)"-"-(1)", "a-1"-"-(a,1)", "a - 1"-"-(a,1)", "a -1"-"-(a,1)",
     "[-1]"-"[-1]", "- - 1"-"-(-(1))", "-(-(1))"-"-(-(1))", "+1"-"+(1)", "+ 1"-"+(1)", "-a"-"-(a)",
     "1 -1"-"-(1,1)", "f(-1)"-"f(-1)", "-1^2"-"^(-1,2)", "- 1^2"-"-(^(1,2))", "-(1)^2"-"^(-(1),2)"]).

% An operator without its arguments is an atom, where one can stand.
law((member(T, ["- ", "(-)", "( - )", "[-]", "f(-)", "f(- , a)", "[- , a]", "[- | a]", "{- , a}",
     "f(-, -)", "- = a", "- * a", "a = -", "a = - ", "a * -", "[a | - ]", "\\+ = a", "\\+ , a",
     "- - * a", "- - - * a", "a = \\+", "a = - * b", "a : - : b", "a : - , b"]), shape(T, R)), T-R,
    ["- "-"-", "(-)"-"-", "( - )"-"-", "[-]"-"[-]", "f(-)"-"f(-)", "f(- , a)"-"f(-,a)",
     "[- , a]"-"[-,a]", "[- | a]"-"[-|a]", "{- , a}"-"{}(','(-,a))", "f(-, -)"-"f(-,-)",
     "- = a"-"=(-,a)", "- * a"-"*(-,a)", "a = -"-"=(a,-)", "a = - "-"=(a,-)", "a * -"-"*(a,-)",
     "[a | - ]"-"[a|-]", "\\+ = a"-operator_expected/4, "\\+ , a"-"','(\\+,a)", "- - * a"-"*(-(-),a)",
     "- - - * a"-"*(-(-(-)),a)", "a = \\+"-"=(a,\\+)", "a = - * b"-"=(a,*(-,b))",
     "a : - : b"-":(a,:(-,b))", "a : - , b"-"','(:(a,-),b)"]).
law((member(T, ["(:- )", ":- ", "dynamic", ":- dynamic", "dynamic dynamic a", "dynamic a, b",
     "dynamic -, b", "dynamic (-), b", "table a as b", "is is is", "\\+ is is", "a = dynamic , b",
     "a :- - , b", "?- ?- a", ":- (:- a)", "* = *", "a = *"]), shape(T, R)), T-R,
    ["(:- )"-":-", ":- "-":-", "dynamic"-"dynamic", ":- dynamic"-":-(dynamic)",
     "dynamic dynamic a"-operator_clash/6, "dynamic a, b"-"dynamic(','(a,b))",
     "dynamic -, b"-"dynamic(','(-,b))", "dynamic (-), b"-"dynamic(','(-,b))",
     "table a as b"-"table(as(a,b))", "is is is"-"is(is,is)", "\\+ is is"-operator_balance/8,
     "a = dynamic , b"-quoted_punctuation/11, "a :- - , b"-":-(a,','(-,b))", "?- ?- a"-operator_clash/1,
     ":- (:- a)"-":-(:-(a))", "* = *"-"=(*,*)", "a = *"-"=(a,*)"]).
law((member(T, ["- (a) ", "-(a) b", "- [a]", "-[a]", "- {a}", "-{a}", "- \"a\"", "- 'a'", "- *(a)",
     "- * (a)", "\\+ (*) * a", "'-' a", "'-' * a", "- '*' a", "-(a, b)", "- (a, b)", "-(a)", "-(1)",
     "foo (a)", "- - (a)"]), shape(T, R)), T-R,
    ["- (a) "-"-(a)", "-(a) b"-operator_expected/4, "- [a]"-"-([a])", "-[a]"-"-([a])",
     "- {a}"-"-({}(a))", "-{a}"-colon_expected/2, "- \"a\""-"-(\"a\")", "- 'a'"-"-(a)",
     "- *(a)"-"-(*(a))", "- * (a)"-"*(-,a)", "\\+ (*) * a"-"\\+(*(*,a))", "'-' a"-operator_expected/3,
     "'-' * a"-"*(-,a)", "- '*' a"-operator_expected/5, "-(a, b)"-"-(a,b)", "- (a, b)"-"-(','(a,b))",
     "-(a)"-"-(a)", "-(1)"-"-(1)", "foo (a)"-operator_expected/3, "- - (a)"-"-(-(a))"]).
law((member(T, ["$ a", "$ ^ a", "$ - a", "- $ a", "? a", "@ * a", "$ $ * a", "\\ a", "\\ \\ a",
     "2 - - ^ a", "- ^ a", "- ** a", "a ^ - ^ b", "a * - ^ b", "a * - * b"]), shape(T, R)), T-R,
    ["$ a"-"$(a)", "$ ^ a"-"^($,a)", "$ - a"-operator_clash/0, "- $ a"-"-($(a))",
     "? a"-operator_expected/1, "@ * a"-"*(@,a)", "$ $ * a"-"*($($),a)", "\\ a"-"\\(a)",
     "\\ \\ a"-"\\(\\(a))", "2 - - ^ a"-operator_expected/7, "- ^ a"-operator_expected/3,
     "- ** a"-operator_expected/4, "a ^ - ^ b"-operator_expected/7, "a * - ^ b"-operator_expected/7,
     "a * - * b"-"*(*(a,-),b)"]).
law((member(T, ["! a", "! ; a", "a ! b", "; ", "; a", "(; a)", "(;)", "[;]", "f(;)", "f(; a)", "{;}",
     "[a ; ]", "f(a : )", "{a ; }", "(a : )", "- ;", "(- ; )", "a ; ; b", "a ; * b", "a : , b"]),
     shape(T, R)), T-R,
    ["! a"-operator_expected/1, "! ; a"-";(!,a)", "a ! b"-operator_expected/1, "; "-";",
     "; a"-operator_expected/1, "(; a)"-operator_expected/2, "(;)"-";", "[;]"-"[;]", "f(;)"-"f(;)",
     "f(; a)"-operator_expected/3, "{;}"-"{}(;)", "[a ; ]"-punct(;, ']')/4,
     "f(a : )"-operator_balance/5, "{a ; }"-punct(;, '}')/4, "(a : )"-operator_balance/4,
     "- ;"-punct(;, '.')/3, "(- ; )"-punct(;, ')')/4, "a ; ; b"-operator_expected/5,
     "a ; * b"-operator_expected/5, "a : , b"-quoted_punctuation/3]).

% With operators of a program: x is an argument of lower priority, y also of the same.
operators([op(700, fx, pfx), op(700, fy, pfy), op(700, xfx, ixx), op(700, yfx, iyx), op(700, xfy, ixy),
    op(701, xfx, i701), op(699, xfx, i699), op(700, xf, xsf), op(700, yf, ysf), op(701, xf, s701),
    op(400, xf, s400), op(700, xfx, both), op(700, fy, both), op(300, fy, low), op(300, xfx, low),
    op(700, fy, mix), op(700, xf, mix)]).
:- operators(L), maplist([op(P, T, N)]>>op(P, T, syntax_test:N), L).
law((member(T, ["pfx ixx a", "pfx iyx a", "pfx ixy a", "pfx i701 a", "pfx i699 a", "pfy ixx a",
     "pfy iyx a", "pfy ixy a", "pfy i701 a", "pfy i699 a", "pfx ixx", "pfx i701", "pfx i699",
     "pfy ixx"]), shape(syntax_test, T, R)), T-R,
    ["pfx ixx a"-operator_expected/7, "pfx iyx a"-"iyx(pfx,a)", "pfx ixy a"-operator_expected/7,
     "pfx i701 a"-"i701(pfx,a)", "pfx i699 a"-operator_expected/8, "pfy ixx a"-operator_expected/7,
     "pfy iyx a"-operator_expected/7, "pfy ixy a"-operator_expected/7, "pfy i701 a"-operator_expected/8,
     "pfy i699 a"-operator_expected/8, "pfx ixx"-"pfx(ixx)", "pfx i701"-operator_balance/8,
     "pfx i699"-"pfx(i699)", "pfy ixx"-"pfy(ixx)"]).
law((member(T, ["pfx xsf", "pfx ysf", "pfx s701", "pfx s400", "pfy xsf", "pfy ysf", "pfy s701",
     "pfy s400", "- s400", "- xsf", "- xsf s701", "pfx xsf s701", "pfx xsf xsf", "pfy ysf ysf",
     "a ysf ysf"]), shape(syntax_test, T, R)), T-R,
    ["pfx xsf"-"pfx(xsf)", "pfx ysf"-"ysf(pfx)", "pfx s701"-"s701(pfx)", "pfx s400"-"pfx(s400)",
     "pfy xsf"-"pfy(xsf)", "pfy ysf"-"pfy(ysf)", "pfy s701"-"pfy(s701)", "pfy s400"-"pfy(s400)",
     "- s400"-"s400(-)", "- xsf"-"xsf(-)", "- xsf s701"-"s701(xsf(-))", "pfx xsf s701"-"s701(pfx(xsf))",
     "pfx xsf xsf"-operator_clash/2, "pfy ysf ysf"-"pfy(ysf(ysf))", "a ysf ysf"-"ysf(ysf(a))"]).
law((member(T, ["- both a", "- low a", "both both a", "low low a", "both ixx a", "both i701 a", "- mix",
     "- mix a", "mix mix", "a mix", "mix ixx a", "mix i701 a", "mix s701", "mix xsf", "a both b",
     "a low b", "both", "both a"]), shape(syntax_test, T, R)), T-R,
    ["- both a"-operator_clash/0, "- low a"-operator_clash/0, "both both a"-"both(both(a))",
     "low low a"-"low(low(a))", "both ixx a"-operator_expected/8, "both i701 a"-operator_expected/9,
     "- mix"-"-(mix)", "- mix a"-operator_clash/0, "mix mix"-"mix(mix)", "a mix"-"mix(a)",
     "mix ixx a"-operator_expected/7, "mix i701 a"-operator_expected/8, "mix s701"-"mix(s701)",
     "mix xsf"-"mix(xsf)", "a both b"-"both(a,b)", "a low b"-"low(a,b)", "both"-"both",
     "both a"-"both(a)"]).
law((member(T, ["a ixx b ixx c", "a iyx b iyx c", "a ixy b ixy c", "a iyx b ixy c", "a ixy b iyx c",
     "a i699 b ixx c", "pfx pfx a", "pfy pfy a", "pfx pfy a", "pfy pfx a", "pfx a ixx b", "pfy a ixy b",
     "a ixx pfx b", "a ixy pfy b"]), shape(syntax_test, T, R)), T-R,
    ["a ixx b ixx c"-operator_clash/4, "a iyx b iyx c"-"iyx(iyx(a,b),c)",
     "a ixy b ixy c"-"ixy(a,ixy(b,c))", "a iyx b ixy c"-operator_clash/4,
     "a ixy b iyx c"-"ixy(a,iyx(b,c))", "a i699 b ixx c"-"ixx(i699(a,b),c)",
     "pfx pfx a"-operator_clash/2, "pfy pfy a"-"pfy(pfy(a))", "pfx pfy a"-operator_clash/2,
     "pfy pfx a"-"pfy(pfx(a))", "pfx a ixx b"-operator_clash/2, "pfy a ixy b"-"pfy(ixy(a,b))",
     "a ixx pfx b"-operator_clash/4, "a ixy pfy b"-"ixy(a,pfy(b))"]).

% What the options of reading give.
read_with(Text, Options, Read) :-
    open_string(Text, S), call_cleanup(read_term(S, Read, Options), close(S)).
law(read_with("f(X, _Y, X, _). ", [variable_names(N), variables(V)], T), T-N-V,
    [f(A, B, A, C)-['X'=A, '_Y'=B]-[A, B, C]]).
law(read_with("f(_A, _A, _B, __C, __C, _d, _1, X, _). ", [singletons(S)], T), T-S,
    [f(A, A, B, C, C, D, E, F, _)-['_B'=B, '_d'=D, '_1'=E, 'X'=F]]).
law((read_with(" /* x */ f(a, B) % c\n. g.", [term_position(P), comments(C)], T),
     findall(X, member(_-X, C), Xs)), T-P-Xs,
    [f(a, _)-'$stream_position'(9, 1, 9, 9)-["/* x */", "% c"]]).
law(read_with("% one\n  f(a). % two\n", [comments(C), syntax_errors(error)], T), T-C,
    [f(a)-['$stream_position'(0, 1, 0, 0)-"% one"]]).
law(read_with("foo(a, B + c, \"s\", [x, y|Z], {q}, - 1, -1). ", [subterm_positions(P)], _), P,
    [term_position(0, 42, 0, 3, [4-5, term_position(7, 12, 9, 10, [7-8, 11-12]),
     string_position(14, 17), list_position(19, 27, [20-21, 23-24], 25-26),
     brace_term_position(29, 32, 30-31), term_position(34, 37, 34, 35, [36-37]), 39-41])]).
law(read_with("x:(- a, b) :- [], 'q r'(). ", [subterm_positions(P)], _), P,
    [term_position(0, 25, 11, 13, [term_position(0, 10, 1, 2, [0-1, parentheses_term_position(2, 10,
     term_position(3, 9, 6, 7, [term_position(3, 6, 3, 4, [5-6]), 8-9]))]),
     term_position(14, 25, 16, 17, [14-16, term_position(18, 25, 18, 23, [])])])]).
law((member(T, ["", " ", "% c\n"]), read_with(T,
     [variable_names(N), variables(V), singletons(S), comments(C)], X)), X-N-V-S-C,
    [end_of_file-[]-[]-[]-[], end_of_file-[]-[]-[]-[],
     end_of_file-[]-[]-[]-['$stream_position'(0, 1, 0, 0)-"% c"]]).
law((member(O, [double_quotes(atom), double_quotes(codes), double_quotes(chars),
     double_quotes(string)]), read_with("\"ab\". ", [O], T)), T, [ab, [97, 98], [a, b], "ab"]).
law((member(O, [back_quotes(codes), back_quotes(string)]), read_with("`ab`. ", [O], T)), T,
    [[97, 98], "ab"]).
law(read_with("` = `. ", [back_quotes(symbol_char)], T), T, raises(syntax_error(illegal_character))).
law((member(O, [var_prefix(true), var_prefix(false)]),
     read_with("f(Ab, _c). ", [O, variable_names(N)], T)), T-N,
    [f('Ab', A)-['_c'=A], f(B, C)-['Ab'=B, '_c'=C]]).
law(read_with("p :- a, b. ", [module(syntax_test)], T), T, [(p:-a, b)]).
law((member(M, [syntax_test, user]), catch(read_with("a ixx b. ", [module(M)], T),
     error(syntax_error(E), _), T = E)), M-T, [syntax_test-ixx(a, b), user-operator_expected]).
law((member(O, [quiet, fail, dec10]), open_string("a b. c. ", S),
     ( read_term(S, T, [syntax_errors(O)]) -> true ; T = no ), read(S, U)), O-T-U,
    [quiet-no-c, fail-no-c, dec10-c-end_of_file]).
law((member(O, [foo(1), foo, syntax_errors(foo), syntax_errors(_), syntax_errors(1), double_quotes(foo),
     double_quotes(_), module(_), module(1), variable_names(a), variables(a), singletons(a),
     singletons(warning), comments(a), term_position(a), subterm_positions(a), cycles(true),
     cycles(foo), backquoted_string(true), 1, _]),
     catch(( read_with("f(X). ", [O], _) -> E = yes ; E = no ), error(E, _), true)), O-E,
    [foo(1)-yes, foo-yes, syntax_errors(foo)-yes, syntax_errors(_)-instantiation_error,
     syntax_errors(1)-type_error(atom, 1), double_quotes(foo)-domain_error(double_quotes, foo),
     double_quotes(_)-instantiation_error, module(_)-instantiation_error, module(1)-type_error(atom, 1),
     variable_names(a)-no, variables(a)-no, singletons(a)-no, singletons(warning)-yes, comments(a)-no,
     term_position(a)-no, subterm_positions(a)-no, cycles(true)-yes, cycles(foo)-type_error(bool, foo),
     backquoted_string(true)-yes, 1-type_error(option, 1), _-instantiation_error]).
law((member(O, [_, foo, [_|_], [variables(V)|_], [variables(V)|foo]]),
     catch(( read_with("f(X). ", O, _) -> E = yes ; E = no ), error(E, _), true)), O-E,
    [_-instantiation_error, foo-type_error(list, foo), [_|_]-instantiation_error,
     [variables(_)|_]-instantiation_error, [variables(_)|foo]-type_error(list, foo)]).
law(read_with("f(X, Y). ", [variables(V), variables(W), variable_names(M), variable_names(N)],
    _), V-W-M-N, [_-[A, B]-_-['X'=A, 'Y'=B]]).

% The same from a text.
law((member(T, ['f(X, Y, X)', "a % c", '', '% c', "a.", "a. b", foo('X'), 12, [0'a], [a], "a b"]),
     catch(( term_string(R, T, []) -> true ; R = no ), error(E, _), R = E)), T-R,
    ['f(X, Y, X)'-f(A, _, A), "a % c"-a, ''-end_of_file, '% c'-end_of_file, "a."-a, "a. b"-a,
     foo('X')-type_error(string, foo('X')), 12-type_error(string, 12), [97]-a, [a]-a,
     "a b"-syntax_error(operator_expected)]).
law((member(T, ['f(X, Y, X)', "a % c", '', '% c', "a.", "a. b", foo('X'), 12, [0'a], [a], "a b"]),
     catch(( term_to_atom(R, T) -> true ; R = no ), error(E, _), R = E)), T-R,
    ['f(X, Y, X)'-f(A, _, A), "a % c"-a, ''-syntax_error(end_of_string),
     '% c'-syntax_error(end_of_string), "a."-a, "a. b"-a, foo('X')-type_error(string, foo('X')), 12-12,
     [97]-a, [a]-a, "a b"-syntax_error(operator_expected)]).
law((member(T, ['f(X, Y, X)', "a % c", '', '% c', "a.", "a. b", foo('X'), 12, [0'a], [a], "a b", _]),
     catch(( atom_to_term(T, R, Bs) -> true ; R = no ), error(E, _), R = E)), T-R-Bs,
    ['f(X, Y, X)'-f(A, B, A)-['X'=A, 'Y'=B], "a % c"-a-[], ''-syntax_error(end_of_string)-_,
     '% c'-syntax_error(end_of_string)-_, "a."-a-[], "a. b"-a-[],
     foo('X')-type_error(string, foo('X'))-_, 12-12-[], [97]-a-[], [a]-a-[],
     "a b"-syntax_error(operator_expected)-_, _-instantiation_error-_]).
law((member(T, ['f(X, Y, X)', "a % c", '', '% c', "a.", "a. b", foo('X'), 12, [0'a], [a], "a b", _]),
     catch(( read_term_from_atom(T, R, [variable_names(Bs)]) -> true ; R = no ), error(E, _),
     R = E)), T-R-Bs,
    ['f(X, Y, X)'-f(A, B, A)-['X'=A, 'Y'=B], "a % c"-a-[], ''-end_of_file-[], '% c'-end_of_file-[],
     "a."-a-[], "a. b"-a-[], foo('X')-type_error(string, foo('X'))-_, 12-type_error(string, 12)-_,
     [97]-a-[], [a]-a-[], "a b"-syntax_error(operator_expected)-_, _-instantiation_error-_]).
law((member(T, ["", '', " ", "% x", "end_of_file", 12, foo(x), [0'a], [a], "a b"]),
     catch(( term_string(R, T) -> true ; R = no ), error(E, _), R = E)), T-R,
    [""-syntax_error(end_of_string), ''-syntax_error(end_of_string), " "-syntax_error(end_of_string),
     "% x"-syntax_error(end_of_string), "end_of_file"-end_of_file, 12-12,
     foo(x)-type_error(string, foo(x)), [97]-a, [a]-a, "a b"-syntax_error(operator_expected)]).
law((member(O, [error, dec10, quiet, fail]),
     catch(( term_string(T, "a b", [syntax_errors(O)]) -> true ; T = no ), error(E, _), T = E)), O-T,
    [error-syntax_error(operator_expected), dec10-end_of_file, quiet-no, fail-no]).
law(term_to_atom(f(_, a), "f(X, Y)"), x, [x]).
law(term_to_atom(T, 'f(X,Y,X)'), T, [f(A, _, A)]).
law((term_to_atom(f(X, Y, X, [Y|X], {Y}), A), term_to_atom(T, A)), T, [f(A, B, A, [B|A], {B})]).
law(term_to_atom(f('A', "s", 'b c', [1, '2'], {- 1}), A), A, ['f(\'A\',"s",\'b c\',[1,\'2\'],{- 1})']).
law((term_string(T, S), string(S), sub_string(S, 0, 1, _, C)), T-C, [_-"_"]).

% Text without meaning may be long, inside a term and between terms.
blank(N, C, S) :- char_code(C, Code), format(string(S), "~*c", [N, Code]).
gap(Parts, All) :- atomics_to_string(Parts, All).
law((blank(200000, ' ', B), gap(["a", B, ". b. "], T), open_string(T, S), read(S, X), read(S, Y),
     character_count(S, N)), X/Y/N, [a/b/200005]).
law((blank(200000, '\n', B), gap(["f(a,", B, "b). c. d e"], T), open_string(T, S), read(S, X),
     line_count(S, L), read(S, Y),
     catch(read(S, _), error(E, stream(_, L1, C1, N1)), true)), X/L/Y/E/L1/C1/N1,
    [f(a, b)/200001/c/syntax_error(end_of_file)/200001/10/200013]).
law((blank(200000, x, B), gap(["a /* ", B, " */ b. c. "], T), open_string(T, S),
     catch(read(S, _), error(E, stream(_, L, C, N)), true), read(S, Y)), E/L/C/N/Y,
    [syntax_error(operator_expected)/1/200009/200008/c]).
law((blank(200000, x, B), gap(["% ", B, "\na. "], T), open_string(T, S),
     read_term(S, X, [term_position(P)]), stream_position_data(line_count, P, L),
     stream_position_data(char_count, P, N)), X/L/N, [a/2/200003]).
law((blank(200000, 'é', B), gap(["'", B, "'"], T), term_to_atom(X, T), atom_length(X, N)), N, [200000]).
law((blank(200000, ' ', B), gap(["\"", B, "\" a"], T),
     catch(term_to_atom(_, T), error(E, string(_, N)), true)), E/N,
    [syntax_error(operator_expected)/200002]).
law((tmp_file(gap, F), blank(100000, ' ', B), setup_call_cleanup(open(F, write, O),
     format(O, "a.~s~nb(~w c.~nd.~n", [`  `, B]), close(O)), setup_call_cleanup(open(F, read, S),
     ( read(S, X), catch(read(S, _), error(E, file(_, L, C, N)), true), read(S, Y) ), close(S)),
     delete_file(F)), X/E/L/C/N/Y, [a/syntax_error(operator_expected)/2/100004/100008/d]).

:- initialization(( check_laws(syntax), halt )).
