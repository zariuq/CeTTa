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

:- initialization(( check_laws(messages), halt )).
