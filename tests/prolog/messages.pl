% Messages: their text, where they go, and what a program can change about it.
:- use_module(laws).
:- use_module(library(debug)).
:- discontiguous law/3.
:- multifile prolog:message//1, user:message_hook/3, user:message_property/2.
:- dynamic seen/2, hooked/0, user:message_property/2.

prolog:message(greeting(X)) --> ['Hello ~w'-[X], nl, 'and ~q'-['Good bye']].
prolog:message(plain) --> [plain].
prolog:message(coloured) --> [ansi(bold, 'bold ~w', [1]), ' ', url('file.pl':3), ' ', url('http://x.y', text)].
prolog:message(flushed) --> [part, flush].
prolog:message(at_line) --> [at_same_line, tail].
prolog:message(kept) --> [begin(comment, _), inner, end(_)].
user:message_hook(T, K, _) :- hooked, assertz(seen(K, T)).

lines(T, S) :-
    phrase(prolog:translate_message(T), L), with_output_to(string(S), print_message_lines(current_output, 'P ', L)).
% The first line that says something about W.
about(T, W, L) :-
    lines(T, S), split_string(S, "\n", " ", Ls), member(L, Ls), sub_string(L, _, _, _, W), !.
greeted(1).
greeted(1, 2).
chosen_by_rules(X) => X = 1.
shown(L, S) :- with_output_to(string(S), print_message_lines(current_output, '', L)).
shown(P, L, S) :- with_output_to(string(S), print_message_lines(current_output, P, L)).
caught(G, Seen) :-
    retractall(seen(_, _)),
    setup_call_cleanup(assertz(hooked), ignore(catch(G, _, true)), retractall(hooked)),
    findall(K-T, seen(K, T), Seen).

law(shown(['a ~w'-[1], nl, b, nl], S), S, ["a 1\nb\n"]).
law(shown('P ', [a, nl, b, nl], S), S, ["P a\nP b\n"]).
law(shown(kind(informational), [a, nl], S), S, ["% a\n"]).
law(shown('P~N', [a, nl], S), S, ["P\na\n"]).
law(shown(['~q and ~a'-['A', b], ' ', 3, ' ', "str", nl], S), S,
    ["'A' and b \n    [[ EXCEPTION while printing message 3\n       with arguments []:\n       raised: type_error(text,3)\n    ]]\n str\n"]).
law(shown([ansi(bold, 'x~w', [1]), nl], S), S, ["x1\n"]).
law(shown([url('http://x.y', label), ' ', url('f.pl':12), ' ', url('f.pl':12:3), nl], S), S,
    ["label f.pl:12 f.pl:12:3\n"]).
law(shown([a, flush], S), S, ["a"]).
law(shown([begin(foo, _), a, end(_), nl], S), S, ["a\n"]).
law(shown([], S), S, ["\n"]).
law(shown(['~w'-1, nl], S), S, ["1\n"]).
law(lines(greeting(you), S), S, ["P Hello you\nP and 'Good bye'\n"]).
law(lines(plain, S), S, ["P plain\n"]).
law(lines(coloured, S), S, ["P bold 1 file.pl:3 text\n"]).
law(lines(format("~w-~w", [a, b]), S), S, ["P a-b\n"]).
law(lines(no_such_message(1), S), S, ["P Unknown message: no_such_message(1)\n"]).
law(lines(error(type_error(integer, a), _), S), S,
    ["P Type error: `integer' expected, found `a' (an atom)\n"]).
law(lines(error(type_error(integer, a), context(foo/2, _)), S), S,
    ["P foo/2: Type error: `integer' expected, found `a' (an atom)\n"]).
law(lines(error(domain_error(positive, -1), _), S), S,
     ["P Domain error: `positive' expected, found `-1'\n"]).
law(lines(error(existence_error(file, 'x.pl'), _), S), S, ["P file `'x.pl'' does not exist\n"]).
law(lines(error(existence_error(key, k, dict), _), S), S, ["P key `k' does not exist in dict\n"]).
law(lines(error(permission_error(modify, static_procedure, p/1), _), S), S,
    ["P No permission to modify static procedure p/1\n"]).
law(lines(error(representation_error(max_arity), _), S), S, ["P Cannot represent due to `max_arity'\n"]).
law(lines(error(evaluation_error(zero_divisor), _), S), S,
    ["P Arithmetic: evaluation error: `zero_divisor'\n"]).
law(lines(error(instantiation_error, _), S), S, ["P Arguments are not sufficiently instantiated\n"]).
law(lines(error(uninstantiation_error(x), _), S), S, ["P Uninstantiated argument expected, found x\n"]).
law(lines(error(syntax_error(cannot_start_term), _), S), S, ["P Syntax error: Illegal start of term\n"]).
law(lines(error(timeout_error(read, s), _), S), S, ["P Timeout in read from s\n"]).
law(lines(unhandled_exception(ball), S), S, ["P Unhandled exception: Unknown message: ball\n"]).
law(lines(goal_failed(directive, user:p), S), S, ["P Goal (directive) failed: user:p\n"]).

% Who calls a predicate that does not exist may have meant another one.
law(lines(error(existence_error(procedure, not_at_all_here/1), _), S), S,
    ["P Unknown procedure: not_at_all_here/1\n"]).
law(lines(error(existence_error(procedure, greeted/3), _), S), S,
    ["P Unknown procedure: greeted/3\nP   However, there are definitions for:\n\c
     P         greeted/1 [user]\nP         greeted/2 [user]\n"]).
law(lines(error(existence_error(procedure, greted/1), _), S), S,
    ["P Unknown procedure: greted/1\nP   However, there are definitions for:\n\c
     P         greeted/1 [user]\nP         greeted/2 [user]\n"]).
law(about(error(existence_error(procedure, elsewhere:greeted/3), _), "greeted/2", L), L,
    ["P         greeted/2 [user]"]).
law(about(error(existence_error(procedure, atom_lenght/2), _), "atom_length", L), L,
    ["P         atom_length/2 [ISO]"]).
law(about(error(existence_error(procedure, nb_setvall/2), _), "nb_setval/2", L), L,
    ["P         nb_setval/2 [built-in]"]).
law((append([], [], _), about(error(existence_error(procedure, append/7), _), "append/3", L)), L,
    ["P         append/3 [library(lists)]"]).
law(about(error(existence_error(procedure, (?-)/1), _), "is the", L), L, ["P   ?- is the Prolog prompt"]).
law(about(error(existence_error(procedure, (:-)/2), _), "must", L), L,
    ["P   Rules must be loaded from a file"]).
law(about(error(existence_error(procedure, m:(^)/2), _), "2nd", L), L,
    ["P   ^/2 can only appear as the 2nd argument of setof/3 and bagof/3"]).
law(lines(error(existence_error(procedure, greeted), _), S), S, ["P procedure `greeted' does not exist\n"]).
law(lines(error(existence_error(procedure, greeted//1), _), S), S,
    ["P procedure `greeted//1' does not exist\n"]).

law(lines(error(permission_error(assert, procedure, chosen_by_rules/1), _), S), S,
    ["P chosen_by_rules/1: an SSU (Head => Body) predicate cannot have normal Prolog clauses\n"]).
law(lines(error(permission_error(assert, procedure, greeted/1), _), S), S,
    ["P No permission to assert procedure `greeted/1'\n"]).
law((about(error(permission_error(modify, static_procedure, greeted/1), _), "Defined at", L),
     sub_string(L, _, _, _, "messages.pl:")), x, [x]).
law(lines(error(permission_error(import_into(m), procedure, greeted/1), context(import/1, 'name clash')), S), S,
    ["P import/1: No permission to import greeted/1 into m (name clash)\n"]).
law(lines(error(permission_error(import_into(m), procedure, greeted/1), context(import/1, already_from(n))), S), S,
    ["P import/1: No permission to import greeted/1 into m (already imported from n)\n"]).
law(lines(error(loop_error(mine(x)), file_search([mine=mine(a), mine=mine(a)])), S), S,
    ["P File search: too many levels of indirections on: mine(x)\nP     Used alias expansions:\n\c
     P         file_search_path(mine, mine(a))\nP         file_search_path(mine, mine(a))\n"]).
law(lines(unwind(abort), S), S, ["P Execution Aborted\n"]).
law(lines(unwind(other), S), S, ["P Unknown \"unwind\" exception: other\n"]).
law(lines(unhandled_exception(unwind(other)), S), S,
    ["P Unhandled exception: Unknown \"unwind\" exception: other\n"]).
law(lines(no_exported_op(m, op(700, xfx, =>>)), S), S,
    ["P Operator m:op(700,xfx,=>>) is not exported (still defined)\n"]).

law(caught(print_message(error, plain), L), L, [[error-plain]]).
law(caught(print_message(silent, plain), L), L, [[silent-plain]]).
law(caught(print_message(informational, format("a", [])), L), L, [[informational-format("a", [])]]).
law(caught(print_message(nosuch, plain), L), L, [[nosuch-plain]]).
law((nodebug(topic_c), debug(topic_c), debugging(topic_c)), x, [x]).
law((nodebug(topic_c), debugging(topic_c)), x, []).
law((nodebug(topic_c), debugging(topic_c, X)), X, [false]).
law((debug(topic_c), findall(X, debugging(topic_c, X), L)), L, [[true]]).

law(assertion(true), x, [x]).

law((message_property(error, prefix(_)) -> true ; true), x, [x]).
law((assertz((user:message_property(error, prefix('>> ')))), shown(kind(error), [a, nl], S),
     retractall(user:message_property(_, _))), S,
    [">> a\n"]).
law((assertz((user:message_property(my_kind, prefix('~NM: ')))), shown(kind(my_kind), [a, nl, b, nl], S),
     retractall(user:message_property(_, _))), S,
    ["M: a\nM: b\n"]).

% The parts that a program or a library builds its own messages of.
:- multifile prolog:error_message//1, prolog:message_location//1.
prolog:error_message(own_error(X)) --> ['Own error ~w'-[X]].
prolog:message_location(own_place(X)) --> ['At ~w: '-[X]].
place(X, L) :- once(phrase('$messages':swi_location(X), L)).
formal(X, L) :- once(phrase('$messages':term_message(X), L)).
law(place(file(f, 1, 2, 3), L), L, [[url(f:1:3), ': ']]).
law(place(file(f, 1, -1, _), L), L, [[url(f:1), ': ']]).
law(place(stream(s, 1, 2, 3), L), L, [['Stream ~w:~d:~d '-[s, 1, 3]]]).
law(place(context(m:foo/1, _), L), L, [[ansi(code, '~q', [m:foo/1]), ': ']]).
law(place(context(system:atom_length/2, _), L), L, [[ansi(code, '~q', [atom_length/2]), ': ']]).
law(place(own_place(1), L), L, [['At ~w: '-[1]]]).
law((member(X, [_, foo, f:1, file(f, 1), string("a", 1)]), place(X, L)), L, [[], [], [], [], []]).
law(formal(own_error(1), L), L, [['Own error ~w'-[1]]]).
law(formal(format("x~w", [1]), L), L, [["x~w"-[1]]]).
law((formal(type_error(integer, a), L), shown(L, S)), S, ["Type error: `integer' expected, found `a' (an atom)\n"]).
law((member(X, [foo, [], greeting(1), error(foo, _)]), formal(X, L)), L-X,
    [['Unknown error term: ~p'-[foo]]-foo, ['Unknown error term: ~p'-[[]]]-[],
     ['Unknown error term: ~p'-[greeting(1)]]-greeting(1), ['Unknown error term: ~p'-[error(foo, A)]]-error(foo, A)]).
law(phrase('$messages':prolog_message(goal_failed(directive, user:x)), L), L, [['Goal (~w) failed: ~p'-[directive, user:x]]]).
law((member(X, [foo, greeting(1), format(a, []), error(type_error(integer, a), _), unwind(abort)]),
     phrase('$messages':prolog_message(X), _)), x, []).
law(lines(decl_no_effect(hash(user:here/1)), S), S, ["P Deprecated declaration has no effect: hash(user:here/1)\n"]).
% A message without a kind has no words in front.
law(caught(print_message([], greeting(1)), L), L, [[[]-greeting(1)]]).
law(print_message([a], greeting(1)), x, raises(type_error(atom, [a]))).
law((shown(kind([]), [a, nl], S), shown([], [a, nl], T)), S-T, ["a\n"-"a\n"]).

:- initialization(( check_laws(messages), halt )).
