:- use_module(laws).
:- use_module(library(backcomp)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- discontiguous law/3.

/* Predicates under the names and with the arguments that they had in older versions of the system. */

/* Texts. */
law(( member(G-X, [concat(a, 1, X)-X, concat(X, b, ab)-X, concat("a", b, X)-X,
     concat_atom([a, 1, "s", 2.5], X)-X, concat_atom([], X)-X, concat_atom([a, b, c], '-', X)-X,
     concat_atom(X, '-', 'a-b-c')-X, concat_atom([a, X], '-', 'a-b')-X, string_to_list("abc", X)-X,
     string_to_list(X, `abc`)-X, string_to_list(12, X)-X, string_to_atom("abc", X)-X,
     string_to_atom(X, abc)-X, string_to_atom(`abc`, X)-X, substring(abcdef, 2, 3, X)-X,
     substring("abcdef", 1, 6, X)-X, substring(123, 1, 2, X)-X, substring(abc, 1, X, _)-X,
     sformat(X, "a~w", [1])-X, sformat(X, abc)-X, sformat(X, "~q", 'A')-X]), call(G) ), X,
    [a1, a, ab, 'a1s2.5', '', 'a-b-c', [a, b, c], b, [97, 98, 99], "abc", [49, 50], abc, "abc", abc,
     "bcd", "abcdef", "12", 0, 1, 2, 3, "a1", "abc", "'A'"]).
law(( member(G, [concat_atom([a, _], _), concat_atom(foo, _), concat_atom(_, '', abc), concat(_, _, _),
     substring(abcdef, 0, 2, _), substring(_, 1, 1, _), substring(abc, _, 1, _), sformat(_, "~w", []),
     string_to_list(_, _)]), catch(G, error(E, _), true) ), E,
    [instantiation_error, type_error(list, foo), domain_error(non_empty_atom, ''), instantiation_error,
     domain_error(not_less_than_zero, -1), instantiation_error, instantiation_error,
     format('not enough arguments'), instantiation_error]).
law(( member(P-T, [foo-'a FOO b', 'FOO'-'a foo', foo-'Foo', foo-bar, ''-x, 1-a1, "foo"-"xfoo"]),
     ( '$apropos_match'(P, T) -> R = yes ; R = no ) ), R, [yes, no, yes, no, yes, yes, yes]).

/* Writing and reading. */
law(( member(G, [displayq('A b'+[x]), displayq((a:-b)), displayq("s"), displayq({a}), write_ln('A b'),
     write_ln("s"-'X'), flush, (current_output(S), displayq(S, 1+2))]),
     with_output_to(string(T), G) ), T,
    ["+('A b',[x])", ":-(a,b)", "\"s\"", "{}(a)", "A b\n", "s-X\n", "", "+(1,2)"]).
read_from(Text, Goal, S) :- setup_call_cleanup(open_string(Text, S), Goal, close(S)).
law(( read_from("foo(X, _Y, X) :- bar. b. c", (read_variables(S, T, B), read_clause(S, U),
     read_pending_input(S, Cs, [])), S), string_codes(P, Cs) ), [T, B, U, P],
    [[(foo(A, B, A):-bar), ['X'=A, '_Y'=B], b, " c"]]).
law(( member(T, [f('Ab', c), "abc", 1.5, [a, 'B']]), write_length(T, N, []) ), N, [7, 3, 3, 5]).
law(( write_length(abcdef, N, [max_length(3)]) ), N, []).

/* Lists and terms. */
law(( member(L, [[a], [], [a|_], foo, _]), ( proper_list(L) -> R = yes ; R = no ) ), R,
    [yes, yes, no, no, no]).
law(( member(G-X, [free_variables(f(P, Q, P), X)-X, hash_term(foo(_), X)-X,
     sublist(integer, [1, a, 2], X)-X, sublist([Y]>>(Y > 1), [1, 2, 3], X)-X, sublist(integer, [], X)-X,
     sumlist([1, 2.5], X)-X, 'C'([a, b], a, X)-X, 'C'(X, a, [b])-X, merge_set([a, c], [b, c], X)-X,
     merge([a, c], [b, c], X)-X, merge([a, a], [a], X)-X, merge([1, 3], [2, 3.0], X)-X,
     merge([b, a], [c], X)-X, merge([], [], X)-X]), call(G) ), X,
    [[_, _], _, [1, 2], [2, 3], [], 3.5, [b], [a, b], [a, b, c], [a, b, c, c], [a, a, a],
     [1, 2, 3.0, 3], [b, a, c], []]).
law(( member(G, [checklist(integer, [1, 2]), checklist(integer, [1, a]), sublist(integer, [1, a], [a]),
     'C'([], _, _)]), ( G -> R = yes ; R = no ) ), R, [yes, no, no, no]).
law(( hash_term(foo(a, 1), H), term_hash(foo(a, 1), I), H == I ), x, [x]).

/* Flags and modules. */
law(( set_feature(former_flag, 1), feature(former_flag, A), set_feature(former_flag, 2),
     feature(former_flag, B), feature(bounded, C) ), [A, B, C], [[1, 2, false]]).
law(( member(G, [set_feature(bounded, true), set_feature(_, 1)]), catch(G, error(E, _), true) ), E,
    [permission_error(modify, flag, bounded), instantiation_error]).
law(( '$version'(V), current_prolog_flag(version, W), V == W, '$arch'(A, _),
     current_prolog_flag(arch, B), A == B, '$argv'(C), current_prolog_flag(os_argv, D), C == D ), x,
    [x]).
law(( member(T, [a:b:c, _:a, former_m:d]), '$strip_module'(T, M, P) ), M-P,
    [b-c, user-(_:a), former_m-d]).
law(former_m:'$strip_module'(T:a,M,P),T-M-P,[X-former_m-(X:a)]).
law('$strip_module'(one:two:1:x,M,P),M-P,[two-(1:x)]).
law(( '$module'(A, former_m), '$module'(B, A), '$module'(C, C) ), [A, B, C], [[user, former_m, user]]).
law(( current_module(lists, F), file_base_name(F, B),
     ( current_module(no_such_module, _) -> R = yes ; R = no ) ), B-R, ['lists.pl'-no]).
law(( export_list(lists, L), member(P, [append/3, last/2]), memberchk(P, L) ), P, [append/3, last/2]).
law(( set_base_module(former_n:former_m), findall(M, import_module(former_n, M), Ms) ), Ms,
    [[former_m]]).

/* Goals and their ends. */
:- dynamic seen/1.
end_of(G, Rs) :-
    retractall(seen(_)), ( catch(G, _, true) -> true ; true ), findall(R, retract(seen(R)), Rs).
law(( member(G, [true, fail, throw(x), member(_, [1, 2]), once(member(_, [1, 2]))]),
     end_of(call_cleanup(G, R, assertz(seen(R))), Rs) ), Rs,
    [[exit], [fail], [exception(x)], [!], [exit]]).
law(( end_of(setup_and_call_cleanup(assertz(seen(s)), assertz(seen(g)), assertz(seen(c))), A),
     end_of(setup_and_call_cleanup(assertz(seen(s)), fail, R, assertz(seen(R))), B),
     end_of(setup_and_call_cleanup(fail, true, assertz(seen(c))), C) ), [A, B, C],
    [[[s, g, c], [s, fail], []]]).
law(( '$sig_atomic'(member(X, [1, 2])) ), X, [1]).
law(( at_initialization(assertz(seen(restored))), ( seen(restored) -> R = yes ; R = no ) ), R, [no]).
law(( trie_new(T), trie_insert_new(T, f(_), H), nonvar(H),
     ( trie_insert_new(T, f(_), _) -> R = yes ; R = no ) ), R, [no]).

/* Times. */
law(( convert_time(0, S), split_string(S, " ", "", P), length(P, N), string_length(S, L),
     last(P, Y) ), [N, L, Y], [[6, 24, "1970"]]).
law(( member(T, [0, 1000000000.5, 1700000000.123]),
     convert_time(T, Y, Mo, _, _, _, S, Ms) ), [Y, Mo, S, Ms],
    [[1970, 1, 0, 0], [2001, 9, 40, 500], [2023, 11, 20, 123]]).
law(( member(T, [_, a]), catch(convert_time(T, _), error(E, _), true) ), E,
    [instantiation_error, type_error(time, a)]).

/* Declarations that say nothing any more. */
:- multifile user:message_hook/3.
user:message_hook(decl_no_effect(_), warning, [F-As]) :- format(string(S), F, As), assertz(seen(S)).
law(( end_of(( index(former(1, 0)), hash(former/2) ), Rs) ), Rs,
    [["Deprecated declaration has no effect: index(user:former(1,0))",
     "Deprecated declaration has no effect: hash(user:former/2)"]]).

:- initialization(( check_laws(former_names), halt )).
