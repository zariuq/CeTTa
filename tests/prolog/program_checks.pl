:- use_module(laws).
:- use_module(library(check)).
:- use_module(library(debug)).
:- use_module(library(lists)).
:- use_module(library(readutil)).
:- discontiguous law/3.

/* What can be found in a program without running it. */

/* A program with mistakes. */
calls_nothing(X) :- nowhere(X), ( \+ not_there -> maplist(no_closure(X), [1], _) ; other_place:nowhere(X) ).
calls_nothing(_) :- findall(X, nowhere(X), _), changing(1), declared(2).
never(1) :- color(blue), \+ color(green), color(_).
never(2) :- once(color(black)), known_to_fail(1), changing(3), color(red), pair(a, _).
color(red).
color(blue).
known_to_fail(2).
pair(X, X) :- atom(X), fail.
:- dynamic changing/1.
:- multifile declared/1.
writes(X) :- format("~w ~w~n", [X]), format("~a~`-t~40|~n", [X]), format(user_error, "~*c", [3, 0'x]).
writes(X) :- format("~y", [X]), format('~2d and ~W', [X]), format("~w", X), debug(writes, "~p", []).
writes(X) :- F = "~w", format(F, X), format(X, [1, 2]), format("~w", [X|_]), format(X), format("~~~i~n", [X]).
texts(X) :- atom_length("s:one", X), format("s:two ~w", ["s:three"]), format(user_error, "s:four", []), marked("s:five").
texts(X) :- string_codes("s:six", _), X == f("s:seven", [a, "s:eight"]), ( atom_length("s:nine", _) -> true ; marked(["s:ten"]) ).
text_fact("s:eleven").
marked(_).
free_fact("s:twelve").
free_grammar(X) --> [X, "s:thirteen"].
numbers(X, Y) :- X = f(1r3), Y is 2r5 + 1, X \== 3r7, Y > 7r9, atom(4).
inside(X) :- lists:append(X, _), lists:not_public(X), user:color(X), system:atom(X), laws:known(X), other_place:here(X), other_place:open_here(X).
:- discontiguous nothing_there/2.
:- dynamic other_place:here/1.
:- multifile other_place:open_here/1.

:- multifile check:trivial_fail_goal/1, check:string_predicate/1, check:valid_string_goal/1.
check:trivial_fail_goal(user:known_to_fail(1)).
check:string_predicate(user:free_fact/1).
check:string_predicate(user:free_grammar//1).
check:valid_string_goal(user:marked(X)) :- string(X).
check:valid_string_goal(marked(X)) :- string(X).

/* told(:Goal, -Messages): what the goal has to say of this program. */
:- dynamic heard/2, listening/0.
:- multifile user:message_hook/3.
user:message_hook(Message, Kind, _) :- listening, Message =.. [check|_], assertz(heard(Kind, Message)).
told(Goal, Messages) :-
    retractall(heard(_, _)),
    setup_call_cleanup(assertz(listening), Goal, retractall(listening)),
    findall(K-M, heard(K, M), Messages).
ours(user:N/A) :- memberchk(N/A, [calls_nothing/1, never/1, writes/1, texts/1, text_fact/1, free_fact/1, free_grammar/3, numbers/2, inside/1]).
caller(clause_term_position(R, _), PI) :- !, clause_property(R, predicate(PI)).
caller(clause(R), PI) :- clause_property(R, predicate(PI)).
callers(Places, PIs) :- findall(PI, ( member(P, Places), caller(P, PI), ours(PI) ), L), sort(L, PIs).

/* strings(+Messages, -Strings) of this program, whose strings begin with s: and do not stand in the laws. */
strings(Messages, Strings) :-
    findall(S, ( member(_-check(string_in_clause(S0, _)), Messages), string_concat("s:", S, S0), S \== "" ), L),
    sort(L, Strings).

/* text_at(+Place, -Text): what stands there in the file. */
text_at(clause_term_position(R, P), Text) :- clause_property(R, file(File)), text_at(file_term_position(File, P), Text).
text_at(file_term_position(File, P), Text) :-
    ( P = From-To -> true ; arg(1, P, From), arg(2, P, To) ),
    read_file_to_string(File, Whole, []), Length is To-From, sub_string(Whole, From, Length, _, Text).
law(( told(list_undefined, Ms), findall(PI-Cs, ( member(warning-check(undefined_procedures, L), Ms),
     member(PI-Ps, L), callers(Ps, Cs), Cs \== [] ), Fs) ), Fs,
    [[(laws:known/1)-[user:inside/1], (lists:not_public/1)-[user:inside/1],
     (other_place:nowhere/1)-[user:calls_nothing/1], (user:no_closure/3)-[user:calls_nothing/1],
     (user:not_there/0)-[user:calls_nothing/1], (user:nowhere/1)-[user:calls_nothing/1]]]).
law(( told(list_trivial_fails, Ms), memberchk(warning-check(trivial_failures), Ms), findall(G-Cs,
     ( member(warning-check(trivial_failure(G, Ps)), Ms), callers(Ps, Cs), Cs \== [] ), Fs0),
     sort(Fs0, Fs) ), Fs, [[(user:color(black))-[user:never/1], (user:color(green))-[user:never/1]]]).
law(( told(list_format_errors, Ms), findall(E, ( member(warning-check(E, G, _), Ms),
     \+ E = format_argv([_|_]), \+ ( E = format_argc(_, _), G = _:format(_, As), As = [_|T],
     \+ is_list(T) ) ), Es0), sort(Es0, Es) ), Es,
    [[format_template(existence_error(format_character, y)), format_argc(1, 0), format_argc(2, 1),
     format_argc(3, 1)]]).
law(( told(list_strings, Ms), strings(Ms, Ss) ), Ss,
    [["eight", "eleven", "nine", "one", "seven", "ten"]]).
law(( member(O-Ns, [[]-[1/3, 3/7], [arithmetic(false)]-[1/3, 3/7],
     [arithmetic(true)]-[1/3, 2/5, 3/7, 7/9]]), told(list_rationals(O), Ms), findall(N/D,
     ( member(_-check(rational_in_clause(S, _)), Ms), rational(S, N, D) ), Ss),
     subtract(Ns, Ss, Missing) ), O-Missing, [[]-[], [arithmetic(false)]-[], [arithmetic(true)]-[]]).
law(( told(list_cross_module_calls, Ms), memberchk(warning-check(cross_module_calls), Ms),
     findall(M:N/A, ( member(warning-check(cross_module_call(M:G, user:inside(_), _)), Ms),
     functor(G, N, A) ), Fs0), sort(Fs0, Fs) ), Fs,
    [[laws:known/1, lists:not_public/1, other_place:here/1]]).
law(( told(list_void_declarations, Ms), findall(K-N/A-D,
     ( member(K-check(void_declaration(user:H, D)), Ms), functor(H, N, A) ), Fs0), sort(Fs0, Fs) ), Fs,
    [[warning-nothing_there/2-(discontiguous)]]).
law(( assertz(second:color(1)), assertz(second:color(1, 2)), assertz(second:atom_length(1)),
     assertz(second:changing(1)), told(list_redefined, Ms),
     findall(K-F-PI, member(K-check(redefined(second, F, PI)), Ms), Fs0), sort(Fs0, Fs) ), Fs,
    [[informational-user-color/1]]).

/* The places. */
law(( told(list_undefined, Ms), findall(T, ( member(_-check(undefined_procedures, Us), Ms),
     member((user:N/_)-Ps, Us), memberchk(N, [nowhere, not_there]), member(P, Ps), text_at(P, T) ),
     Ts0), sort(Ts0, Ts) ), Ts, [["not_there", "nowhere(X)"]]).
law(( told(list_strings, Ms), findall(S-T,
     ( member(_-check(string_in_clause(S, P)), Ms), text_at(P, T) ), Ts), Ts \== [],
     forall(member(S-T, Ts), term_string(S, T)) ), found, [found]).

/* What a check is made of. */
:- dynamic saved/2.
law(( findall(G-W, clause(check:checker(G, W), true), L0), length(L0, N), ( N >= 7 -> true ), findall(G,
     ( member(G, [list_undefined, list_trivial_fails, list_format_errors, list_redefined,
     list_void_declarations, list_autoload, check_predicate_options]), memberchk(G-_, L0) ), Gs) ), Gs,
    [[list_undefined, list_trivial_fails, list_format_errors, list_redefined, list_void_declarations,
     list_autoload, check_predicate_options]]).
law(( findall(G-W, clause(check:checker(G, W), true), L0), retractall(check:checker(_, _)),
     assertz(check:checker(user:( member(X, [1, 2]), assertz(saved(x, X)) ), 'the first')),
     assertz(check:checker(fail, "nothing")), assertz(check:checker(user:assertz(saved(x, 3)), third)),
     told(check, Ms), findall(X, retract(saved(x, X)), Xs), retractall(check:checker(_, _)),
     forall(member(G-W, L0), assertz(check:checker(G, W))) ), Ms-Xs,
    [[informational-check(pass('the first')), informational-check(pass("nothing")),
     informational-check(pass(third))]-[1, 2, 3]]).
law(( member(G, [list_undefined([module_class(user)]), list_trivial_fails([module_class([nothing])]),
     list_strings([module_class([a, user])])]), catch(G, error(E, _), true) ), E,
    [type_error(list(oneof([user, system, library, test, development])), user),
     type_error(oneof([user, system, library, test, development]), nothing),
     type_error(oneof([user, system, library, test, development]), a)]).
law(( told(list_undefined([module_class([test])]), Ms),
     told(list_strings([module_class([development])]), Ms2) ), Ms-Ms2, [[]-[]]).

:- initialization(( check_laws(program_checks), halt )).
