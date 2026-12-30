% Texts that are loaded with the option sandboxed(true). A text can define the predicates of
% its own module. Its directives have to be safe, or to concern only this text.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(sandbox)).
:- dynamic law/3, listens/0, told/1, own/3.
:- discontiguous law/3, own/3.

:- multifile user:message_hook/3.
user:message_hook(Term, Kind, _) :-
    listens, memberchk(Kind, [error, warning]), \+ Term = goal_failed(_, _), short(Term, Short), assertz(told(Short)).
short(initialization_error(_, E, _), start(S)) :- !, short(E, S).
short(error(permission_error(call, sandboxed, G), _), refused) :- nonvar(G), !.
short(error(permission_error(A, B, _), _), A-B) :- atomic(B), !.
short(error(permission_error(A, B, _), _), A-N) :- !, functor(B, N, _).
short(error(instantiation_error, _), refused) :- !.
short(error(E, _), N) :- !, functor(E, N, _).
short(T, N) :- functor(T, N, _).

% hit leaves a mark that no safe goal can leave.
:- dynamic system:was_hit/0.
hit :- assertz(system:was_hit).

file(Text, Module, File) :-
    gensym(boxed, Module), tmp_file(boxed, Base), atom_concat(Base, '.pl', File),
    setup_call_cleanup(open(File, write, S), format(S, ":- module(~q, []).~n~w", [Module, Text]), close(S)).
% What is told about the text, and which predicates it has then.
boxed(Text, Told, Has) :-
    file(Text, Module, File), retractall(told(_)), retractall(system:was_hit),
    setup_call_cleanup(assertz(listens), ignore(catch(load_files(File, [sandboxed(true)]), _, true)), retractall(listens)),
    findall(T, retract(told(T)), Told1), once_each(Told1, Told0),
    ( system:was_hit -> Told = [hit|Told0] ; Told = Told0 ),
    findall(N/A, ( current_predicate(Module:N/A), \+ sub_atom(N, 0, _, _, $), functor(H, N, A),
                   \+ predicate_property(Module:H, imported_from(_)) ), Has0),
    sort(Has0, Has),
    unload_file(File).
once_each([X,Y|Xs], Ys) :- X == Y, !, once_each([Y|Xs], Ys).
once_each([X|Xs], [X|Ys]) :- once_each(Xs, Ys).
once_each([], []).
verdict(Text, V) :- boxed(Text, Told, _), ( Told == [] -> V = allowed ; V = Told ).
verdicts(Texts, Vs) :- findall(V, ( member(T, Texts), verdict(T, V) ), Vs).
all(V, Texts) :- forall(member(T, Texts), ( verdict(T, W), ( W == V -> true ; throw(unexpected(T, W)) ) )).

% directives
law(all(allowed, [':- true.', ':- format("").', ':- use_module(library(lists)).', ':- use_module(library(lists), [append/3]).',
    ':- ensure_loaded(library(lists)).', ':- load_files(library(lists), []).', ':- load_files(library(lists), [if(not_loaded)]).',
    ':- dynamic d/1.', ':- dynamic d/1 as incremental.', ':- discontiguous d/1.', ':- multifile d/1.', ':- table d/1.',
    ':- meta_predicate d(0).', ':- public d/1.', ':- thread_local d/1.', ':- volatile d/1.', ':- style_check(-singleton).',
    ':- encoding(utf8).', ':- op(700, xfx, ===>).', ':- op(700, xfx, [===>, ==>>]).', ':- set_prolog_flag(double_quotes, codes).',
    ':- set_prolog_flag(generate_debug_info, false).', ':- set_prolog_flag(occurs_check, true).', ':- assertz(q(1)).',
    ':- retractall(q(_)).', ':- initialization(true).', ':- print_message(silent, x).', '?- true.']), -, [-]).
law(all([refused], [':- user:hit, true.', ':- halt.', ':- nl.', ':- consult(x).', ':- [x].', ':- ensure_loaded(x).',
    ':- autoload(library(lists)).', ':- reexport(library(lists)).', ':- set_prolog_flag(gc, false).',
    ':- set_prolog_flag(sandboxed_load, false).', ':- op(700, xfx, user:(===>)).', ':- op(700, xfx, system:(===>)).',
    ':- op(_, _, _).', ':- assertz((q(1) :- true)).', ':- assertz(user:q(1)).', ':- nb_setval(a, 1).', ':- module_transparent d/1.',
    ':- redefine_system_predicate(write(_)).', ':- set_module(class(library)).', ':- license(gpl).', ':- create_prolog_flag(a, b, []).',
    ':- load_files(x, [sandboxed(false)]).', ':- load_files(x, [module(other)]).', '?- halt.', ':- catch(halt, _, true).']), -, [-]).
law(verdicts([':- dynamic m:d/1.', ':- dynamic a/1, m:b/1.', ':- multifile user:portray/1.', ':- multifile prolog:message//1.',
              ':- user:true.', ':- lists:append([], [], _).', ':- include(\'/etc/hostname\').', ':- include(\'../x\').', ':- include(library(lists)).',
              ':- initialization(true, main).'], V), V,
    [[[directive-sandboxed], [directive-sandboxed], [directive-sandboxed], [directive-sandboxed],
      [execute-sandboxed_directive], [execute-sandboxed_directive], [execute-sandboxed_directive], [execute-sandboxed_directive],
      [execute-sandboxed_directive], [register-initialization]]]).
law(boxed('d(1).\nd(X) :- user:hit, e(X).', T, H), T-H, [[]-[d/1]]).

% goals that start with the text
law(verdicts([':- initialization(user:hit).', ':- initialization(main).\nmain :- halt.', ':- initialization(main).\nmain.',
              ':- initialization(user:hit, now).'], V), V, [[[start(refused)], [start(refused)], allowed, [start(refused)]]]).

% clauses for other modules
law(verdicts(['m:foo(1).', 'm:foo(X) :- bar(X).', 'm:foo --> [].', 'system:foo(1).', 'user:portray(_).', 'foo(X) :- m:bar(X).'], V), V,
    [[[assert-sandboxed_clause], [assert-sandboxed_clause], [assert-sandboxed_clause], [assert-sandboxed_clause],
      [assert-sandboxed_clause], allowed]]).
law(boxed('m:foo(1).\nfoo(2).', _, H), H, [[foo/1]]).

% what rewrites the text
law(boxed('term_expansion(a, b).\na.', T, H), T-H, [[]-[b/0, term_expansion/2]]).
law(boxed('goal_expansion(a, b) :- halt.\nc :- a.', T, H), T-H, [[refused]-[c/0, goal_expansion/2]]).
law(boxed(':- use_module(library(yall)).\n:- use_module(library(apply)).\np(L) :- maplist([X]>>(X=1), L).', T, _), T, [[]]).

% the flag and the option
law(( current_prolog_flag(sandboxed_load, F0), file(':- dynamic d/1.', _, File), load_files(File, [sandboxed(true)]), unload_file(File),
      current_prolog_flag(sandboxed_load, F1) ), F0-F1, [false-false]).
law(( setup_call_cleanup(set_prolog_flag(sandboxed_load, true),
          ( file(':- halt.', _, File), retractall(told(_)),
            setup_call_cleanup(assertz(listens), load_files(File, []), retractall(listens)), findall(T, retract(told(T)), Ts),
            catch(load_files(File, [sandboxed(false), if(true)]), error(E, _), true) ),
          set_prolog_flag(sandboxed_load, false)), unload_file(File) ), Ts-E, [[refused]-permission_error(leave, sandbox, -)]).

:- initialization(( check_laws(sandboxed_loads), halt )).
