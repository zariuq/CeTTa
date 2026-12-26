% read_term_with_history/2: terms from a prompt, and commands about earlier ones.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3.
:- dynamic([said/1, on/0]).

user:message_hook(Term, Kind, _) :- on, Kind \== silent, assertz(said(Kind-Term)).

% The first term of Text, and what is said before it.
reads(Text, Term, Said) :- reads(Text, [], Term, Said).
reads(Text, Options, Term, Said) :-
    retractall(said(_)),
    setup_call_cleanup(( open_string(Text, S), assertz(on) ),
                       once(read_term_with_history(Term, [input(S)|Options])),
                       ( retractall(on), close(S) )),
    findall(X, retract(said(X)), Said).

law(reads("a. b.\n", T, S), T-S, [a-[]]).
law(reads("  % c\n/* d */ a(X, Y, X).\n", T, S), T-S, [a(Ax, _, Ax)-[]]).
law(reads("a(X, Y, X).\n", [variable_names(N)], T, S), T-N-S, [a(Ax, Bx, Ax)-['X'=Ax, 'Y'=Bx]-[]]).
law(reads("", T, S), T-S, [end_of_file-[]]).
law(reads("X = \"s\", Y = 0'a, Z = 'q r'.\n", T, S), T-S, [(_="s", _=97, _='q r')-[]]).
law(reads("a.\n", [prompt('~! ?- '), no_save([a]), foo(bar)], T, S), T-S, [a-[]]).
law(( open_string("a(X). ", S), read_term_with_history(T, _{input:S, variable_names:N}), close(S) ), T-N, [a(X)-['X'=X]]).

% Several terms of one stream.
both(Text, A-B) :- setup_call_cleanup(open_string(Text, S), ( read_term_with_history(A, [input(S)]), read_term_with_history(B, [input(S)]) ), close(S)).
law(both("a. b.\n", P), P, [a-b]).
law(both("a. % c\n\nb.\n", P), P, [a-b]).
law(both("a(\n  1).\nb.", P), P, [a(1)-b]).

% No earlier terms are kept, so none is found.
law(reads("!!.\na.\n", T, S), T-S, [a-[query-history(no_event), query-history(no_event)]]).
law(reads("!1.\na.\n", T, S), T-S, [a-[query-history(no_event)]]).
law(reads("!foo.\na.\n", T, S), T-S, [a-[query-history(no_event)]]).
law(reads("p(!!, a).\na.\n", T, S), T-S, [a-[query-history(no_event), query-history(no_event)]]).
law(reads("a !b.\nc.\n", T, S), T-S, [c-[query-history(no_event)]]).

% An exclamation mark is a reference only before a word, a number or another
% one, and outside of quotes.
law(reads("p(X) :- a, !, b.\n", T, S), T-S, [(p(_):-a, !, b)-[]]).
law(reads("'!!'.\n", T, S), T-S, ['!!'-[]]).
law(reads("\"!a\".\n", T, S), T-S, ["!a"-[]]).
law(reads("'it\\'s !a'.\n", T, S), T-S, ['it\'s !a'-[]]).
law(reads("! .\n", T, S), T-S, [!-[]]).
law(reads("!.\n", T, S), T-S, [!-[]]).
law(reads("(!; a).\n", T, S), T-S, [(!;a)-[]]).
law(reads("[!|_].\n", T, S), T-S, [[!|_]-[]]).

% The commands.
law(reads("history.\na.\n", T, S), T-S, [a-[query-history(no_history)]]).
law(reads("!help.\na.\n", T, S), T-S, [a-[help-history(help('!history', '!help'))]]).
law(reads("h.\na.\n", [show(h)], T, S), T-S, [a-[query-history(no_history)]]).
law(reads("q.\na.\n", [help(q), show(h)], T, S), T-S, [a-[help-history(help(h, q))]]).
law(reads("history(1).\n", T, S), T-S, [history(1)-[]]).
law(reads("history.\n", [show(h)], T, S), T-S, [history-[]]).
law(reads("'history'.\n", T, S), T-S, [history-[]]).

% It reads on after a mistake, and until the term is the one that is wanted.
law(reads("a b.\nc.\n", T, [error-error(E, _)]), T-E, [c-syntax_error(operator_expected)]).
law(reads("X.\nc.\n", T, [error-error(E, _)]), T-E, [c-instantiation_error]).
law(reads("a.\nb(1).\nb(2).\n", b(X), S), X-S, [1-[]]).
law(reads("a(X).\nb(Y).\n", [variable_names(['Y'=_])], T, S), T-S, [b(_)-[]]).

% Options.
module(history_test, Goal) :- '$current_typein_module'(M), setup_call_cleanup(module(history_test), Goal, module(M)).
:- op(700, xfx, history_test:(===>)).
law((reads("a ===> b.\n", [module(history_test)], T, S), T =.. L), L-S, [[===>, a, b]-[]]).
law(read_term_with_history(_, foo), x, raises(type_error(list, foo))).
law(read_term_with_history(_, [prompt(p(_))]), x, raises(type_error(atom, p(_)))).

% Options that are no list
law(( member(O, [foo, [prompt(p)|x]]), catch(read_term_with_history(_, O), error(E, _), true) ), E,
    [type_error(list, foo), type_error(list, x)]).

:- initialization(( check_laws(history), halt )).
