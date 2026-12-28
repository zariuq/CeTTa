% Predicates under the names they have in older systems. The program names no library: the first call
% loads the one that has the predicate.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.

% A term without operators, its lists as compounds.
displayed(T, S) :- with_output_to(string(S), display(T)).
law(( member(T, [1+2*3, [a, b], [1|2], 'A b', "str", {a, b}, {}, -(1), - a, 1 - (-1), a:b:c, '$VAR'(3),
     [], '[]', (a :- b, c ; d -> e), (a | b), 1.0, 1r3, f((a :- b)), 'don''t', 'a\nb', f(;, '|', !),
     (:- dynamic p/1)]), displayed(T, S) ), S,
    ["+(1,*(2,3))", "'[|]'(a,'[|]'(b,[]))", "'[|]'(1,2)", "'A b'", "\"str\"", "{}(','(a,b))", "{}",
     "-(1)", "-(a)", "-(1,-1)", ":(a,:(b,c))", "'$VAR'(3)", "[]", "'[]'", ":-(a,;(','(b,c),->(d,e)))",
     "'|'(a,b)", "1.0", "1r3", "f(:-(a,b))", "'don\\'t'", "'a\\nb'", "f(;,'|',!)",
     ":-(dynamic(/(p,1)))"]).
law(( displayed(f(X, [Y|X]), S), term_string(T, S), T =@= f(X, [Y|X]) ), yes, [yes]).
law(( numlist(1, 50000, L), displayed(L, S), string_length(S, N) ), N, [638896]).
law(( open_null_stream(S), display(S, f(1+2)), character_count(S, N), close(S) ), N, [9]).
law(display(no_such_stream, a), x, raises(existence_error(stream, no_such_stream))).
law(display(_, a), x, raises(instantiation_error)).

% What a call of a missing predicate does. The flag of a module has other values today than it had.
unknown_in(M, Old, New, Now) :-
    ( M:unknown(Old, New) -> true ; Old = none ), current_prolog_flag(M:unknown, Now).
law(( member(V, [error, warning, fail]), member(New, [trace, fail, _]),
     set_prolog_flag(old_m:unknown, V), unknown_in(old_m, Old, New, Now) ), [V, Old, New, Now],
    [[error, trace, trace, error], [error, trace, fail, fail], [error, trace, trace, error],
     [warning, trace, trace, error], [warning, trace, fail, fail], [warning, trace, trace, error],
     [fail, fail, trace, error], [fail, fail, fail, fail], [fail, fail, trace, error]]).
law(( member(New, [error, warning, foo, 1]), set_prolog_flag(old_m:unknown, fail),
      unknown_in(old_m, Old, New, Now) ), [Old, New, Now],
    [[none, error, fail], [none, warning, fail], [none, foo, fail], [none, 1, fail]]).
law(( member(Old, [trace, fail, error]), set_prolog_flag(old_m:unknown, error),
     ( old_m:unknown(Old, fail) -> R = yes ; R = no ),
     current_prolog_flag(old_m:unknown, Now) ), [Old, R, Now],
    [[trace, yes, fail], [fail, no, error], [error, no, error]]).
law(( old_m:unknown(_, fail), ( old_m:nowhere(1) -> A = yes ; A = no ), old_m:unknown(_, trace),
      catch(old_m:nowhere(1), error(E, _), true) ), A-E,
    [no-existence_error(procedure, old_m:nowhere/1)]).
law(( unknown(old_m:A, old_m:fail), current_prolog_flag(old_m:unknown, B), old_m:unknown(C, trace),
      current_prolog_flag(unknown, D) ), [A, B, C, D], [[trace, fail, fail, error]]).
law(( unknown(old_m:_, fail) ; unknown(_, old_m:fail) ; old_m:unknown(old_n:_, trace) ), x, []).

% Whether a file that is missing raises an error or fails.
law(( fileerrors(A, off), current_prolog_flag(fileerrors, B),
     ( see('/no/such/file') -> R = yes ; R = no ), fileerrors(C, on),
     catch(see('/no/such/file'), error(E, _), true) ), [A, B, R, C, E],
    [[true, false, no, false, existence_error(source_sink, '/no/such/file')]]).
law(fileerrors(X, X), X, [true]).
law(fileerrors(false, off), x, []).
law(fileerrors(_, maybe), x, raises(type_error(bool, maybe))).
law(fileerrors(_, _), x, raises(instantiation_error)).

law(( debug, current_prolog_flag(debug, A), debug, nodebug, current_prolog_flag(debug, B),
     nodebug ), A-B, [true-false]).

% A file is loaded again. What it no longer has is gone.
written(File, Text) :- setup_call_cleanup(open(File, write, S), write(S, Text), close(S)).
old_file(Text, File) :- tmp_file(old, F), atom_concat(F, '.pl', File), written(File, Text).
law(( old_file("again(1). again(2). gone(1).\n", F), reconsult(F), findall(X, again(X), A),
     ( catch(gone(_), _, fail) -> B = yes ; B = no ), written(F, "again(3).\n"), reconsult(F),
     findall(X, again(X), C), ( catch(gone(_), _, fail) -> D = yes ; D = no ),
     delete_file(F) ), [A, B, C, D], [[[1, 2], yes, [3], no]]).
law(( old_file(":- module(old_file, [again_here/0]). again_here.\n", F), old_n:reconsult([F]),
     delete_file(F), old_n:again_here, module_property(old_file, exports(E)) ), E, [[again_here/0]]).
law(reconsult([]), x, [x]).
law(reconsult(_), x, raises(instantiation_error)).
law(reconsult('/no/such/file'), x, raises(existence_error(source_sink, '/no/such/file'))).

law(( member(P, [display/1, display/2, reconsult/1, unknown/2, fileerrors/2, debug/0, nodebug/0]),
     P = N/A, functor(H, N, A), predicate_property(H, imported_from(M)),
     ( predicate_property(H, meta_predicate(D)) -> true ; D = none ) ), P-M-D,
    [display/1-edinburgh-none, display/2-edinburgh-none, reconsult/1-edinburgh-reconsult(:),
     unknown/2-edinburgh-unknown(:, :), fileerrors/2-edinburgh-none, debug/0-edinburgh-none,
     nodebug/0-edinburgh-none]).

:- initialization(( check_laws(old_names), halt )).
