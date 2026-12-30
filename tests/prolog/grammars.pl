% Grammar rules, the grammar libraries, and lists that are read from a file
% as far as they are looked at.
:- use_module(laws).
:- use_module(library(dcg/basics)).
:- use_module(library(dcg/high_order)).
:- use_module(library(pure_input)).
:- use_module(library(lazy_lists)).
:- discontiguous law/3.

parse(G, Text, Rest) :- string_codes(Text, Cs), phrase(user:G, Cs, R), string_codes(Rest, R).
all(G, Text) :- string_codes(Text, Cs), phrase(user:G, Cs).
made(G, S) :- phrase(user:G, Cs), !, string_codes(S, Cs).

law(parse(integer(X), "12a", R), X/R, [12/"a"]).
law(parse(integer(X), "-12", R), X/R, [-12/""]).
law(parse(integer(X), "+12", R), X/R, [12/""]).
law(parse(integer(X), "x", R), X/R, []).
law(parse(float(X), "1.5e3x", R), X/R, [1500.0/"x"]).
law(parse(float(X), "12", R), X/R, []).
law(parse(number(X), "12", R), X/R, [12/""]).
law(parse(number(X), "-1.5", R), X/R, [-1.5/""]).
law(parse(number(X), "1.", R), X/R, [1/"."]).
law(parse(number(X), "inf", R), X/R, []).
law(parse(xinteger(X), "fFg", R), X/R, [255/"g"]).
law(parse(digits(X), "12a", R), X/R, [[49, 50]/"a"]).
law(parse(xdigits(X), "1fg", R), X/R, [[1, 15]/"g"]).
law(parse(digit(X), "12", R), X/R, [49/"2"]).
law(parse(blanks, "  \t\nx", R), R, ["x"]).
law(parse(blank, "x", R), R, []).
law(parse(white, " x", R), R, ["x"]).
law(parse(whites, " \t\nx", R), R, ["\nx"]).
law(parse(nonblank(X), "xy", R), X/R, [120/"y"]).
law(parse(nonblanks(X), "xy z", R), X/R, [[120, 121]/" z"]).
law(parse(blanks_to_nl, "  \nx", R), R, ["x"]).
law(parse(string(X), "ab", R), X/R, [[]/"ab", [97]/"b", [97, 98]/""]).
law(all((string(X), "-", string(Y)), "a-b-c"), X/Y, [[97]/[98, 45, 99], [97, 45, 98]/[99]]).
law(parse(string_without(",", X), "ab,c", R), X/R, [[97, 98]/",c"]).
law(parse(alpha_to_lower(X), "Ab", R), X/R, [97/"b"]).
law(parse(prolog_symbol(X), ":-a", R), X/R, raises(existence_error(procedure, prolog_symbol/3))).
law(parse(csym(X), "_a", R), X/R, ['_a'/""]).
law(parse(csyms, "ab1-", R), R, raises(existence_error(procedure, csyms/2))).
law(parse(prolog_var_name(X), "Abc d", R), X/R, ['Abc'/" d"]).
law(parse(remainder(X), "abc", R), X/R, [[97, 98, 99]/""]).
law(parse(eos, "", R), R, [""]).
law(parse(eol, "\nx", R), R, ["x"]).
law(made(integer(12), S), S, ["12"]).
law(made(float(1.5), S), S, ["1.5"]).
law(made(number(-3), S), S, ["-3"]).
law(made(xinteger(255), S), S, ["ff"]).
law(made(atom(foo), S), S, ["foo"]).
law(made(atom("a b"), S), S, ["a b"]).
law(made(integer(a), S), S, raises(type_error(evaluable, a/0))).

item(X) --> integer(X).
law(all(sequence(item, Xs), "1"), Xs, [[1]]).
law(all(sequence(item, ",", Xs), "1,2,3"), Xs, [[1, 2, 3]]).
law(all(sequence(item, ",", Xs), ""), Xs, [[]]).
law(all(sequence("[", item, ",", "]", Xs), "[1,2]"), Xs, [[1, 2]]).
law(all(sequence("[", item, ",", "]", Xs), "[]"), Xs, [[]]).
law(all(sequence(digit, Xs), "12"), Xs, [[49, 50]]).
law(parse(sequence(digit, Xs), "12", R), Xs/R, [[49, 50]/"", [49]/"2", []/"12"]).
law(made(sequence(item, ",", [1, 2, 3]), S), S, ["1,2,3"]).
law(made(sequence("[", item, ",", "]", [1, 2]), S), S, ["[1,2]"]).
law(all(optional("a", []), "a"), x, [x]).
law(all(optional("a", []), ""), x, [x]).
law(all(optional("a", "b"), "b"), x, [x]).
law(made(foreach(member(X, [1, 2, 3]), integer(X)), S), S, ["123"]).
law(made(foreach(member(X, [1, 2, 3]), integer(X), ", "), S), S, ["1, 2, 3"]).
law(made(foreach(fail, integer(_)), S), S, [""]).

pushed, "x" --> "y".
call_it(G) --> call(G, a).
eats(A, [A|T], T).
cutting --> "a", !, "b".
cutting --> "ac".
negated --> \+ "a", [_].
branching(X) --> ( "a" -> { X = 1 } ; "b", { X = 2 } ; { X = 3 } ).
soft(X) --> ( ( "a" ; "a" ) *-> { X = 1 } ; { X = 2 } ).
piped(X) --> { X = 1 }, "a" | { X = 2 }, "b".
variable(G) --> G.
in_module --> basics:integer(_).
law(phrase(pushed, "yz", R), R, raises(type_error(list, "yz"))).
law(phrase(call_it(eats), [a, b], R), R, [[b]]).
law(all(cutting, "ac"), x, []).
law(all(negated, "b"), x, [x]).
law(all(negated, "a"), x, []).
law(parse(branching(X), "b", R), X/R, [2/"", 3/"b"]).
law(findall(X, parse(soft(X), "a", _), L), L, [[1, 1]]).
law(all(piped(X), "b"), X, [2]).
law(all(variable("ab"), "ab"), x, [x]).
law(all(variable(item(X)), "7"), X, [7]).
law(phrase(_, [a]), x, raises(instantiation_error)).
law(phrase(1, [a]), x, raises(type_error(callable, 1))).
law(phrase([a], foo), x, raises(type_error(list, foo))).
law(phrase([a], [a|b]), x, []).
law(phrase([a], L), L, [[a]]).
law((dcg_translate_rule((a --> b, "c", {d}, !, \+ e, [f]), R)), R,
    [(a(A, B):-b(A, C), C=[99|D], (d, E=D), (!, F=E), (\+e(F, _), G=F), G=[f|B])]).
law((dcg_translate_rule((a, [p] --> b), R)), R, [(a(A, B):-b(A, C), B=[p|C])]).
law((dcg_translate_rule((a --> X), R), X = X), R, [(a(A, B):-phrase(_, A, B))]).
law((dcg_translate_rule((1 --> b), R)), R, raises(type_error(callable, 1))).
law((dcg_translate_rule((a --> 1), R)), R, raises(type_error(callable, 1))).
law((dcg_translate_rule((_ --> 1), R)), R, raises(instantiation_error)).
% A rule cannot define a construct of grammars.
law((member(H, [!, {}, {a}, \+ a, (a;b), (a|b), (a->b), (a*->b), [a], m:(!), (a,b)]),
     catch(dcg_translate_rule((H, [x] --> b), _), error(E, _), true)), E,
    [permission_error(define, dcg_nonterminal, !), permission_error(define, dcg_nonterminal, {}),
     permission_error(define, dcg_nonterminal, {a}), permission_error(define, dcg_nonterminal, \+ a),
     permission_error(define, dcg_nonterminal, (a;b)), permission_error(define, dcg_nonterminal, '|'(a,b)),
     permission_error(define, dcg_nonterminal, (a->b)), permission_error(define, dcg_nonterminal, (a*->b)),
     permission_error(define, dcg_nonterminal, [a]), permission_error(define, dcg_nonterminal, !),
     permission_error(define, dcg_nonterminal, (a,b))]).
law(dcg_translate_rule((! ==> b), R), R, raises(permission_error(define, dcg_nonterminal, !))).
% A module qualifies the goals of a body, and the innermost one counts. A list
% and a cut have none.
law(dcg_translate_rule((a --> m:(b, [x], !, {c}, \+ d, X, n:e, call(f))), R), X-R,
    [X-(a(S0,S) :- m:b(S0,S1), S1 = [x|S2], (!, S3 = S2), (m:c, S4 = S3), (\+ m:d(S4,_), S5 = S4),
                   phrase(m:X,S5,S6), n:e(S6,S7), m:call(f,S7,S))]).
law(dcg_translate_rule((a --> M:(b -> c ; d | {e})), R), M-R,
    [M-(a(S0,S) :- (M:b(S0,S1) -> M:c(S1,S) ; M:d(S0,S)) ; M:e, S = S0)]).
law(dcg_translate_rule((a, m:[x] --> b), R), R, [(a(S0,S) :- b(S0,S1), S = [x|S1])]).
law((member(B, [m:n:X, m:X:b]), dcg_translate_rule((a --> B), (_ :- G))), X-G,
    [X1-phrase(n:X1,_,_), X2-(X2:b(_,_))]).
% {} consumes nothing. Among alternatives it leaves the lists of the others alone.
empty(b) --> ( {} ; [x] ).
empty(c) --> ( [x] ; {} ).
empty(d) --> ( {}, {} ; [x] ).
law((member(X, [b,c,d]), member(L, [[], [x]]), findall(S, phrase(user:empty(X), L, S), Ss)), X-L-Ss,
    [b-[]-[[]], b-[x]-[[x],[]], c-[]-[[]], c-[x]-[[],[x]], d-[]-[[]], d-[x]-[[x],[]]]).
law((member(B, [({};[a]), ([a];{}), ({},{};[a]), (b;{},!), \+ {}]), findall(L, catch(phrase(B, L), error(_,_), fail), Ls)),
    B-Ls, [({};[a])-[[],[a]], ([a];{})-[[a],[]], ({},{};[a])-[[],[a]], (b;{},!)-[], (\+ {})-[]]).
law((member(B, [({},{}), ({},{},{}), ({}->{}), ({},({};{}))]), phrase(B, [a], Y)), B-Y,
    [({},{})-[a], ({},{},{})-[a], ({}->{})-[a], ({},({};{}))-[a], ({},({};{}))-[a]]).
law((member(B, [({},{}), ({},!), ({},[b],{})]), phrase(B, X, Y)), B-X-Y,
    [({},{})-A-A, ({},!)-C-C, ({},[b],{})-[b|D]-D]).
law(findall(X, phrase(({},{}), X), L), L, [[[]]]).
law((phrase(({},{}), X, Y), X == Y), x, [x]).
% As a whole body it is a name like any other.
law((member(G, [phrase({}, _), phrase({}, [], _), phrase(m:{}, _), call_dcg({}, [], _)]),
     catch(G, error(E, _), true)), E,
    [existence_error(procedure, {}/2), existence_error(procedure, {}/2),
     existence_error(procedure, m:{}/2), existence_error(procedure, {}/2)]).
% An open list is no list here.
law(phrase([a|_], _), x, raises(type_error(list, [a|_]))).
law(dcg_translate_rule((a --> b, [x|_]), _), x, raises(type_error(list, [x|_]))).
law(dcg_translate_rule((a, [x|_] --> b), _), x, raises(type_error(list, [x|_]))).

file_with(Text, File) :-
    tmp_file(laws, File), setup_call_cleanup(open(File, write, S), write(S, Text), close(S)).
from_file(G, Text) :-
    file_with(Text, F), call_cleanup(phrase_from_file(user:G, F), delete_file(F)).
lines([L|Ls]) --> string_without("\n", L), "\n", !, lines(Ls).
lines([]) --> [].
up_to_error --> string(_), "!", !, syntax_error(bang).
law((from_file(lines(Ls), "ab\nc\n\n"), maplist([C, A]>>atom_codes(A, C), Ls, As)), As, [[ab, c, '']]).
law((numlist(1, 3000, Ns), atomic_list_concat(Ns, "\n", T0), atom_concat(T0, "\n", T),
     from_file(lines(Ls), T), length(Ls, N), last(Ls, C), number_codes(X, C)), N/X,
    [3000/3000]).
law(from_file((string(_), "zz", string(_)), "abc"), x, []).
law(from_file((string(_), lazy_list_character_count(N), "c", remainder(_)), "ab\nc"), N, [3]).
law(catch(from_file(up_to_error, "ab\n!"), error(E, _), true), E, [syntax_error(bang)]).
law((file_with("abc", F), open(F, read, S), lazy_list(lazy_get_codes(S, 2), L), L = [A, B, C|T], T == [],
     close(S), delete_file(F)), [A, B, C],
    [[97, 98, 99]]).
law((file_with("f(X).\ng.\n", F), open(F, read, S), lazy_list(lazy_read_terms(S, []), L), L = [A, B|_],
     close(S), delete_file(F)), A/B,
    [f(_)/g]).
law((file_with("ab\ncd\n", F), open(F, read, S), lazy_list(lazy_read_lines(S, [as(atom)]), L), length(L, 2),
     close(S), delete_file(F)), L,
    [[ab, cd]]).
law((lazy_list([S0, S1, E]>>( S0 < 3 -> E = S0, S1 is S0+1 ), 0, L), L = [A, B|_]), A/B, [0/1]).
law((file_with("abc", F), open(F, read, S), lazy_list(lazy_get_codes(S, 2), L), lazy_list_materialize(L),
     close(S), delete_file(F)), L,
    [[97, 98, 99]]).

:- initialization(( check_laws(grammars), halt )).
