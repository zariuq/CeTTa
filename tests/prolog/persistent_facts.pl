:- use_module(laws).
:- use_module(library(persistency)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(readutil)).
:- discontiguous law/3.

/* Facts that are kept in a file. */

:- persistent role(name:atom, role:oneof([user, admin])), item(any), flag.
:- persistent number(value:integer, notes:list(atom)).

/* A new file for the module, which lets go of the one before. */
fresh(File) :-
    ( db_attached(_) -> db_detach ; true ), tmp_file(facts, File), db_attach(File, []).
/* What the file says, without the time. */
says(File, Terms) :-
    ( exists_file(File) -> read_file_to_terms(File, Terms0, []) ; Terms0 = [] ),
    exclude([created(_)]>>true, Terms0, Terms).
/* A file of somebody else. */
given(File, Text) :-
    ( db_attached(_) -> db_detach ; true ), tmp_file(facts, File),
    setup_call_cleanup(open(File, write, Out), write(Out, Text), close(Out)).
older_text("created(1.0).\n\c
assert(role(ann,user)).\n\c
assert(role(bob,user)).\n\c
asserta(role(eve,admin)).\n\c
retract(role(ann,user)).\n\c
assert(item(1)).\n\c
assert(item(1)).\n\c
retractall(item(_),2).\n").
roles(Roles) :- findall(Name-Role, role(Name, Role), Roles).
:- meta_predicate raised(0, -).
raised(Goal, Result) :-
    (   catch(Goal, error(Formal, _), true) -> ( nonvar(Formal) -> Result = Formal ; Result = yes )
    ;   Result = no
    ).

/* Without the messages about terms that are left out. */
:- meta_predicate quiet(0).
:- dynamic silent/0.
:- multifile user:message_hook/3.
user:message_hook(_, Kind, _) :- silent, memberchk(Kind, [error, warning]).
quiet(Goal) :- setup_call_cleanup(assertz(silent), once(Goal), retractall(silent)).
/* Changes are in the module and in the file. */
law(( fresh(F), assert_role(ann, user), assert_role(bob, admin), asserta_role(eve, user), roles(A),
     says(F, B), retract_role(ann, _), roles(C), says(F, D) ), [A, B, C, D],
    [[[eve-user, ann-user, bob-admin], [assert(role(ann, user)), assert(role(bob, admin)),
     asserta(role(eve, user))], [eve-user, bob-admin], [assert(role(ann, user)),
     assert(role(bob, admin)), asserta(role(eve, user)), retract(role(ann, user))]]]).
law(( fresh(F), assert_role(ann, user), db_detach, roles(A), db_attach(F, []), roles(B),
     assert_role(bob, user), db_detach, db_attach(F, [sync(close)]), roles(C) ), [A, B, C],
    [[[], [ann-user], [ann-user, bob-user]]]).
law(( fresh(F), maplist(assert_item, [1, 2, 3, 2]), retractall_item(2), retractall_item(9),
     findall(X, item(X), L), says(F, T) ), L-T,
    [[1, 3]-[assert(item(1)), assert(item(2)), assert(item(3)), assert(item(2)),
     retractall(item(2), 2)]]).
law(( fresh(F), assert_flag, ( flag -> A = yes ; A = no ), retract_flag, ( flag -> B = yes ; B = no ),
     says(F, T) ), [A, B, T], [[yes, no, [assert(flag), retract(flag)]]]).
law(( fresh(_), assert_item(1), assert_item(1), ( retract_item(1) -> A = yes ; A = no ),
     findall(x, item(_), L), ( retract_item(7) -> B = yes ; B = no ) ), [A, L, B], [[yes, [x], no]]).

/* What is written can be read again. */
law(( fresh(F), Ts = [f(X, Y, X), 'A b', "str\n", [a|_], -(1), 1-(-1), (a:-b, c), {x}, 1.0e10,
     '\u00e9\u20ac', f(',', '|', '[]', []), - a, \+ b, "", g(_, _), 1r3, (:- dynamic q/1)],
     maplist(assert_item, Ts), db_detach, db_attach(F, []), findall(T, item(T), Us),
     ( Ts =@= Us -> R = same ; R = other(Us) ), ( Y = Y -> true ; true ) ), R, [same]).

/* Values have the types of the declaration. */
law(( fresh(F), member(G, [assert_role(1, user), assert_role(_, user), assert_role(ann, boss),
     asserta_role("ann", user), assert_number(a, []), assert_number(1, [a, 2]), assert_number(1, a),
     assert_number(1, [a, b])]), raised(G, R), says(F, T), length(T, N) ), R-N,
    [type_error(atom, 1)-0, instantiation_error-0, type_error(oneof([user, admin]), boss)-0,
     type_error(atom, "ann")-0, type_error(integer, a)-0, type_error(atom, 2)-0,
     type_error(list(atom), a)-0, yes-1]).

/* When the file is written anew. */
law(( fresh(F), forall(between(1, 9, I), assert_item(I)), retract_item(1), db_sync(gc), says(F, A),
     length(A, N), forall(between(2, 6, I), retract_item(I)), db_sync(gc), says(F, B), assert_item(new),
     says(F, C) ), [N, B, C],
    [[10, [assert(item(7)), assert(item(8)), assert(item(9))], [assert(item(7)), assert(item(8)),
     assert(item(9)), assert(item(new))]]]).
law(( fresh(F), assert_role(ann, user), assert_item(1), assert_item(2), retract_item(1),
     db_sync(gc(always)), says(F, A), db_sync(close), db_sync(nop), db_sync(detach),
     ( db_attached(_) -> D = yes ; D = no ), findall(X, item(X), L) ), [A, D, L],
    [[[assert(role(ann, user)), assert(item(2))], no, [2]]]).

/* Files that are there already. */
law(( older_text(T), given(F, T), db_attach(F, []), roles(A), findall(X, item(X), L) ), A-L,
    [[eve-admin, ann-user, bob-user]-[]]).
law(( member(E, ["assert(item(2", "assert(item(\"a\nb", "assert(item(2))", "assert(item(2)). "]),
     atom_concat("created(1.0).\nassert(item(1)).\n", E, T), given(F, T), quiet(db_attach(F, [])),
     findall(X, item(X), L), assert_item(3), says(F, S) ), L-S,
    [[1]-[assert(item(1)), assert(item(3))], [1]-[assert(item(1)), assert(item(3))],
     [1]-[assert(item(1)), assert(item(3))],
     [1, 2]-[assert(item(1)), assert(item(2)), assert(item(3))]]).
law(( given(F, "created(1.0).\nassert(item(1)).\nassert(other(1)).\nfoo(bar).\nassert(item(2)).\n"),
     quiet(db_attach(F, [])), findall(X, item(X), L) ), L, [[1, 2]]).
law(( tmp_file(facts, F), ( db_attached(_) -> db_detach ; true ), db_attach(F, []),
     ( exists_file(F) -> A = there ; A = no ), assert_item(1),
     ( exists_file(F) -> B = there ; B = no ) ), A-B, [no-there]).

/* One file at a time. */
law(( fresh(F), db_attached(G), ( F == G -> A = same ; A = other ),
     raised(db_attach(F, [sync(none)]), B), atom_concat(F, x, X), raised(db_attach(X, []), E0),
     ( E0 = permission_error(O, T, _) -> E = O-T ; E = E0 ) ), [A, B, E], [[same, yes, attach-db]]).
law(( member(G, [db_attach(_, []), db_attach(f, [sync(foo)]), persistent(foo(a))]),
     ( db_attached(_) -> db_detach ; true ), raised(G, R) ), R,
    [instantiation_error, type_error(oneof([close, flush, none]), foo),
     context_error(nodirective, (persistent foo(a)))]).
law(( ( db_attached(_) -> db_detach ; true ), raised(assert_item(lost), R), db_detach ), R,
    [existence_error(db_file, user)]).

/* What there is. */
law(( findall(P, current_persistent_predicate(P), L), length(L, N),
     ( current_persistent_predicate(assert_role/2) -> A = yes ; A = no ),
     ( current_persistent_predicate(nothing/_) -> B = yes ; B = no ) ), [N, A, B], [[16, yes, no]]).

:- initialization(( check_laws(persistent_facts), halt )).
