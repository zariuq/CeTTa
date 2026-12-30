% What is said while a text is loaded. Everything goes to print_message/2, where a program can
% take it with message_hook/3, and nothing ends the load unless it has to.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- dynamic law/3, told/1, listens/0.
:- discontiguous law/3.

:- multifile user:message_hook/3.
user:message_hook(Term, Kind, _) :-
    listens, memberchk(Kind, [error, warning]), short(Term, Kind, Short), assertz(told(Short)).

% e(E) for an error, w(T) for a warning, without the context. The file has no name.
short(error(E, _), error, e(F)) :- !, unnamed(E, F).
short(error(E, _), warning, w(F)) :- !, unnamed(E, F).
short(initialization_error(G, error(E, _), _:Line), error, e(init(G, E, Line))) :- !.
short(initialization_error(G, E, _:Line), error, e(init(G, ball(E), Line))) :- !.
short(initialization_failure(G, _:Line), warning, w(init(G, Line))) :- !.
short(compiler_warnings(_, List), warning, w(List)) :- !.
short(Term, error, e(Term)).
short(Term, warning, w(Term)).
unnamed(conditional_compilation_error(unterminated, _:Line), unterminated(Line)) :- !.
unnamed(E, E).

text(Text, File) :-
    tmp_file(text, Base), atom_concat(Base, '.pl', File),
    setup_call_cleanup(open(File, write, S), format(S, "~w", [Text]), close(S)).
% What is told about the text, and how the load ends.
says(Text, Told, End) :- text(Text, File), loads(File, Told, End).
loads(File, Told, End) :-
    retractall(told(_)),
    setup_call_cleanup(assertz(listens),
        catch(( load_files(user:File, []) -> End = loaded ; End = failed ), Ball, ended(Ball, End)),
        retractall(listens)),
    findall(T, retract(told(T)), Told), numbervars(Told, 0, _),
    catch(unload_file(File), _, true).
ended(error(E, _), raised(E)) :- !.
ended(E, raised(E)).
told(Text, Told) :- says(Text, Told, loaded).

% directives
law(told(':- fail.', T), T, [[w(goal_failed(directive, user:fail))]]).
law(told(':- no_such_goal(1).', T), T,
    [[e(existence_error(procedure, no_such_goal/1)), w(goal_failed(directive, user:no_such_goal(1)))]]).
law(told('?- fail.', T), T, [[w(goal_failed(directive, user:fail))]]).
law(says(':- throw(x).', T, E), T-E, [[]-raised(x)]).
law(told(':- op(200, foo, a).', T), T,
    [[e(domain_error(operator_specifier, foo)), w(goal_failed(directive, user:op(200, foo, a)))]]).
law(told(':- dynamic(foo/a).', T), T, [[e(type_error(integer, a))]]).
law(told(':- meta_predicate(foo(x)).', T), T,
    [[e(domain_error(meta_argument_specifier, x)), w(goal_failed(directive, user:meta_predicate(foo(x))))]]).
law(told(':- true.', T), T, [[]]).

% goals that start with the text
law(told(':- initialization(fail).', T), T, [[w(init(user:fail, 1))]]).
law(told('\n:- initialization(throw(x)).', T), T, [[e(init(user:throw(x), ball(x), 2))]]).
law(told(':- initialization(no_such_goal, now).', T), T,
    [[e(init(user:no_such_goal, existence_error(procedure, no_such_goal/0), 1))]]).

% files
law(told(':- use_module(library(no_such_library)).', T), T,
    [[e(existence_error(source_sink, library(no_such_library))),
      w(goal_failed(directive, user:use_module(library(no_such_library))))]]).
law(told(':- [no_such_file].', T), T,
    [[e(existence_error(source_sink, no_such_file)), w(goal_failed(directive, user:[no_such_file]))]]).
law(says(':- include(no_such_file).', T, E), T-E, [[]-raised(existence_error(source_sink, no_such_file))]).
law(told(':- load_files(no_such_file, [if(exists)]).', T), T, [[]]).

% conditional parts
law(told(':- if(no_such_goal).\na.\n:- endif.', T), T, [[e(existence_error(procedure, no_such_goal/0))]]).
law(told(':- if(throw(x)).\na.\n:- endif.', T), T, [[e(x)]]).
law(told(':- endif.', T), T, [[e(conditional_compilation_error(no_if, endif))]]).
law(told('\n:- if(true).\na.', T), T, [[e(unterminated(2))]]).

% imports
law(told(':- use_module(library(lists), [no_such/1]).', T), T, [[w(import_private(user, lists:no_such/1))]]).
law(told(':- use_module(library(lists), except([no_such/1])).', T), T,
    [[w(existence_error(export, no_such/1, module(lists)))]]).
law(told(':- use_module(library(lists), foo).', T), T,
    [[e(type_error(import_specifier, foo)), w(goal_failed(directive, user:use_module(library(lists), foo)))]]).
law(told('pairs_keys(a, b).\n:- use_module(library(pairs)).', T), T, [[w(ignored_weak_import(user, pairs:pairs_keys/2))]]).
law(( text(':- module(clash1, [clash/1]).\nclash(a).', A), text(':- module(clash2, [clash/1]).\nclash(b).', B),
      load_files(user:A, []), loads(B, T, E), findall(X, clash(X), Xs) ), T-E-Xs,
    [[e(permission_error(import_into(user), procedure, clash2:clash/1))]-loaded-[a]]).
law(( text(':- module(lacks, [a/1, b/1]).\na(1).', F), loads(F, T, E) ), T-E, [[e(undefined_export(lacks, b/1))]-loaded]).

% clauses
law(told('t1(1).\nt2(1).\nt1(2).', T), T, [[w(discontiguous(t1/1, t2/1))]]).
law(told('1.', T), T, [[e(type_error(callable, 1))]]).
law(told('t3 :- 1.', T), T, [[e(type_error(callable, 1))]]).
law(told('atom_length(1, 2).', T), T, [[e(permission_error(modify, static_procedure, atom_length/2))]]).
law(told('(a, b).', T), T, [[e(cannot_redefine_comma)]]).
law(( text('t4(1).', A), text('t4(2).', B), load_files(user:A, []), loads(B, T, E) ), T-E,
    [[w(redefined_procedure(static, t4/1))]-loaded]).
law(( text('t5(1.\nt5(2).', F), loads(F, [e(syntax_error(E))], loaded) ), E, [operator_expected]).

% variables that occur once
law(told('t6(X).', T), T, [[w(singletons(t6('$VAR'(0)), ['X']))]]).
law(told('t6 :- X = 1, Y = 1.', T), T, [[w(singletons((t6 :- '$VAR'(0) = 1, '$VAR'(1) = 1), ['X', 'Y']))]]).
law(told(':- foo = X.', T), T, [[w(singletons((:- foo = '$VAR'(0)), ['X']))]]).
law(told('t6(_ab).', T), T, [[w(singletons(t6('$VAR'(0)), ['_ab']))]]).
law(( member(Name, ['_', '_X', '__x', '_1']), atomic_list_concat(['t6(', Name, ').'], Text), told(Text, T) ), Name-T,
    ['_'-[], '_X'-[], '__x'-[], '_1'-[]]).
law(told(':- style_check(-singleton).\nt6(X, _Y, _Y) :- ( a ; b(Z) ).', T), T, [[]]).
law(told('t6([X]) --> [X, Y].', T), T, [[w(singletons((t6(['$VAR'(0)]) --> ['$VAR'(0), '$VAR'(1)]), ['Y']))]]).

% marked variables that occur more often, variables of one branch, and of a negation
odd(Text, Names) :- told(Text, Told), findall(N, ( member(w(L), Told), is_list(L), member(O, L), name(O, N) ), Names).
name(always(T, P, X), always(T, P, Y)) :- !, ( X = '$VAR'(_) -> Y = var ; Y = X ).
name(O, N) :- functor(O, N, _).
law(( member(B, ['t7(_X, _X).', 't7(_X) :- t(_X).', 't7(__X, __X).', 't7(_1, _1).', 't7 :- ( b(_X) ; c(_X) ).']), odd(B, N) ), N,
    [[multiton], [multiton], [multiton], [], []]).
law(( member(B, ['q(X) ; r(X)', '( q(X) ; r(X) ), s(X)', '( X = 1 ; true ), s(X)', 'a(X), ( b(X) ; c )',
                 '( q(X), r(X) ; s(X) )', '( q(X, X) ; r )', '( q(X) -> r(X) ; s )', '( q(X) -> r(X) ; s(X) )',
                 '( q ; ( r(X) ; s(X) ) )', '( a ; b ; c(X) ), d(X)', '( a ; b ; c(X) ; d(X) )', '( b(_) ; c )',
                 '( a *-> c(X) ; b(X) )']),
      atomic_list_concat(['t8 :- ', B, '.'], Text), odd(Text, N) ), N,
    [[branch_singleton], [], [], [], [branch_singleton], [], [], [branch_singleton], [branch_singleton], [],
     [branch_singleton], [], [branch_singleton]]).
law(( member(B, ['\\+ r(Y), s(Y)', '\\+ \\+ r(Y)', '\\+ ( r(Y) ; s(Y) )', '( \\+ r(Y) ; s(Y) )', '\\+ ( a(X), \\+ b(X) )',
                 'q(X), \\+ r(X)']),
      atomic_list_concat(['t9 :- ', B, '.'], Text), odd(Text, N) ), N,
    [[negation_singleton], [negation_singleton], [branch_singleton], [negation_singleton], [], []]).
law(( member(B, ['( a -> X = 1 ; b ), q(X)', '( X = 1 ; X = 2 ), q(X)', '( X = 1 ; b )']),
      atomic_list_concat([':- style_check(+var_branches).\nt9 :- ', B, '.'], Text), odd(Text, N) ), N,
    [[unbalanced_var], [], [branch_singleton]]).

% tests whose outcome is known
law(( member(B, ['X == Y, q(X, Y)', 'X == Y, q(X)', 'X \\== Y, q(X, Y)', 'q(X), q(Y), X == Y', 'X == a, q(X)',
                 'X = Y, q(X, Y)']),
      atomic_list_concat(['u1 :- ', B, '.'], Text), odd(Text, N) ), N,
    [[eq_vv], [eq_singleton], [neq_vv], [], [], []]).
law(( member(B, ['var(X), q(X)', 'nonvar(X), q(X)', 'integer(X), q(X)', 'q(X), var(X)', 'X = 1, var(X)', 'is_list(X), q(X)',
                 'ground(X), q(X)', 'var(a)', 'integer(1)', 'atom(1)', 'compound(a)']),
      atomic_list_concat(['u2 :- ', B, '.'], Text), odd(Text, N) ), N,
    [[always(true, var, var)], [always(false, nonvar, var)], [always(false, integer, var)], [], [], [], [],
     [always(false, var, a)], [always(true, integer, 1)], [always(false, atom, 1)], [always(false, compound, a)]]).
law(( member(B, ['u3(X), var(X) => true', 'u3, var(X) => q(X)']), atom_concat(B, '.', Text), odd(Text, N) ), N,
    [[], [always(true, var, var)]]).
law(( odd(':- style_check(-no_effect).\nu4 :- var(X), q(X).', N) ), N, [[]]).

:- initialization(( check_laws(load_messages), halt )).
