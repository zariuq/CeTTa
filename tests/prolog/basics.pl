% The small nonterminals of library(dcg/basics) where the text is not a complete
% list of codes, where the argument is known, and with arguments of a wrong type.
:- use_module(laws).
:- use_module(library(dcg/basics)).
:- use_module(library(pure_input)).
:- discontiguous law/3.

% What a nonterminal leaves of a text.
left(G, Text, Rest) :- string_codes(Text, Cs), call(G, Cs, R), string_codes(Rest, R).
% The first answer, for nonterminals that SWI-Prolog lets answer twice.
first(G, Text, Rest) :- once(left(G, Text, Rest)).

% Nothing is written of a term with variables.
law(atom(_, _, []), x, raises(instantiation_error)).
law(atom(f(a, _), _, []), x, raises(instantiation_error)).
law(atom(f(a, 'B c'), Cs, []), S, [S]) :- atom_codes('f(a,B c)', Cs), S = Cs.
law((atom([], Cs, []), atom_codes(A, Cs)), A, ['[]']).
law((atom("a b", Cs, []), atom_codes(A, Cs)), A, ['a b']).
law((X = f(X), catch(atom(X, _, []), _, true)), x, [x]).
law((numlist(1, 20000, L), atom(L, Cs, []), length(Cs, N)), N, [108895]).

% What follows a written text can be anything, and a text that is no list
% does not begin with it.
law(left(atom(foo), "foobar", R), R, ["bar"]).
law(left(atom(foo), "fob", R), R, []).
law(atom(foo, foo, _), x, []).
law(atom('', foo, R), R, [foo]).
law(atom(foo, Cs, bar), Cs, [[0'f, 0'o, 0'o|bar]]).
law(integer(12, foo, _), x, []).
law(integer(12, [0'1|T], []), T, [[0'2]]).
law(number(1.5, foo, _), x, []).
law(float(1.5, "1.5", _), x, []).
law(xinteger(255, foo, _), x, []).
law((integer(-3, Cs, []), atom_codes(A, Cs)), A, ['-3']).
law((xinteger(-255, Cs, []), atom_codes(A, Cs)), A, ['-ff']).
law(integer(foo, _, _), x, raises(type_error(evaluable, foo/0))).
law(integer(1.5, _, _), x, raises(format_argument_type(d, 1.5))).
law(number(foo, _, _), x, raises(type_error(number, foo))).
law(number(1+2, _, _), x, raises(type_error(number, 1+2))).
law(float(foo, _, _), x, raises(type_error(number, foo))).
law(float(1, _, []), x, []).

% An argument that cannot be what is read is compared, no error.
law(left(xinteger(foo), "ff", _), x, []).
law(left(xinteger(1.5), "1", _), x, []).
law(left(digits([0'1, 0'2]), "123", R), R, ["3"]).
law(left(digits([0'1, 0'2]), "13", _), x, []).
law(left(digits([0'1|T]), "123", R), T-R, [[0'2, 0'3]-""]).
law(left(nonblanks([0'a]), "ab", R), R, ["b"]).
law(left(string_without(`,`, [0'a|T]), "ab,", R), T-R, [[0'b]-","]).

% Codes that are not known are the first ones that fit.
law(digits(D, [_], R), D-R, [[0'0]-[]]).
law(digits(D, [0'7, _], R), D-R, [[0'7, 0'0]-[]]).
law(digits([_, _], Cs, []), Cs, [[0'0, 0'0]]).
law(xdigits(D, [C], R), D/C/R, [[0]/0'0/[]]).
law(nonblanks(D, [_], R), D-R, [[0'!]-[]]).
law(integer(X, [0'1, _], R), X-R, [10-[]]).
law(prolog_var_name(N, [_], R), N-R, ['A'-[]]).
law(prolog_var_name(N, [_, _], R), N-R, ['A0'-[]]).
law(prolog_var_name('A', [C], R), C-R, [0'A-[]]).
law((findall(N, csym(N, [_], []), Ns), length(Ns, L), Ns = [A|_], last(Ns, Z)), L/A/Z, [53/'A'/z]).
law(blanks([_], R), R, [[_]]).
law(white([_], _), x, []).
law(string_without(`,`, S, [A, B], R), S-R, [[]-[A, B]]).
law(string_without([], S, [A, B], R), S-R, [[A, B]-[]]).

% The ends of string_without//2 are only looked at when there is a code.
law(string_without(foo, S, [], R), S-R, [[]-[]]).
law(string_without(foo, _, `x`, _), x, raises(type_error(list, foo))).
law(string_without(12, _, `12`, _), x, raises(type_error(list, 12))).
law(string_without([0'b|_], S, `ab`, R), S-R, [[]-`ab`]).
law(string_without(_, S, `ab`, R), S-R, [[]-`ab`]).
law(string_without("b", S, `ab`, R), S-R, [`a`-`b`]).
law(string_without("b", foo, `ab`, _), x, []).

% A symbol that is known may be any text.
law(first(csym(abc), "abcd", R), R, ["d"]).
law(first(csym('a b'), "a b", R), R, [""]).
law(first(csym("abc"), "abc", R), R, [""]).
law(first(csym(12), "123", R), R, ["3"]).
law(first(csym(1.5), "1.5", R), R, [""]).
law(first(csym(''), "abc", R), R, ["abc"]).
law((once(csym(foo, Cs, [])), atom_codes(A, Cs)), A, [foo]).
law(left(csym(abc), "abx", _), x, []).
law(left(csym([0'a]), "abc", _), x, raises(type_error(atom, [0'a]))).
law(left(csym(f(x)), "abc", _), x, raises(type_error(atom, f(x)))).
law(left(csym(f(x)), "1", _), x, []).
law(left(csym(N), "a1_-", R), N-R, [a1_-"-"]).
law(left(csym(_), "1a", _), x, []).

% The name of a variable is read to its end, and compared then.
law(left(prolog_var_name('Abc'), "Abc d", R), R, [" d"]).
law(left(prolog_var_name('A'), "Abc", _), x, []).
law(left(prolog_var_name('Abcd'), "Abc", _), x, []).
law(left(prolog_var_name(abc), "abc", _), x, []).
law(left(prolog_var_name("Abc"), "Abc", R), R, [""]).
law(left(prolog_var_name(f(x)), "Abc", _), x, raises(type_error(atom, f(x)))).
law(left(prolog_var_name(f(x)), "abc", _), x, []).

% The open end of a lazy list is asked for more.
read_lazily(G, Text, Rest) :-
    tmp_file_stream(text, File, S), format(S, "~w", [Text]), close(S),
    once(phrase_from_file(( G, string(Cs), eos ), File)), delete_file(File), string_codes(Rest, Cs).
law(read_lazily(digits(D), '12ab', R), D-R, [`12`-"ab"]).
law(read_lazily(digits(D), '12', R), D-R, [`12`-""]).
law(read_lazily(nonblanks(D), 'ab c', R), D-R, [`ab`-" c"]).
law(read_lazily(string_without(`,`, D), 'ab,c', R), D-R, [`ab`-",c"]).
law(read_lazily(string_without([], D), 'ab,c', R), D-R, [`ab,c`-""]).
law(read_lazily(csym(N), 'ab_1-', R), N-R, [ab_1-"-"]).
law(read_lazily(csym(ab), 'ab_1-', R), R, ["_1-"]).
law(read_lazily(prolog_var_name('Abc'), 'Abc d', R), R, [" d"]).
law(read_lazily(prolog_var_name('Ab'), 'Abc d', _), x, []).
law(read_lazily(number(N), '12.5e3x', R), N-R, [12500.0-"x"]).
law(read_lazily(number(12.5), '12.5e', R), R, ["e"]).
law(read_lazily(atom(foo), 'foobar', R), R, ["bar"]).
law(read_lazily(atom(foo), 'fob', _), x, []).
law(read_lazily(xinteger(N), 'ff.', R), N-R, [255-"."]).
law(read_lazily(csym(_), '', _), x, []).

:- initialization(( check_laws(basics), halt )).
