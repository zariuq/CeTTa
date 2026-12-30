% Write every test of SWI-Prolog's own test files as one program of plain
% clauses: the unit's helper predicates, the test, and a small runner.
%     swipl extract.pl -- OUT FILE...
%     swipl extract.pl -- --catalog INDEX FILE
:- use_module(library(plunit)).
:- use_module(library(lists)).
:- initialization(main).

main :-
    current_prolog_flag(argv, ['--catalog',Index,File]), !,
    setup_call_cleanup(open(Index, write, S, [encoding(utf8)]),
                       file(catalog(S), File), close(S)),
    halt.
main :-
    current_prolog_flag(argv, [Out|Files]),
    forall(member(F, Files), catch(file(Out, F), E, (print_message(error, E)))),
    halt.

file(Out, File) :-
    absolute_file_name(File, Abs, [file_type(prolog), access(read)]),
    set_test_options([load(always)]),
    findall(U, plunit:current_unit(U, _, _, _), Before),
    load_files(user:Abs, [silent(true)]),
    file_base_name(File, Base0), file_name_extension(Base, _, Base0),
    file_directory_name(File, Dir0), file_base_name(Dir0, Dir),
    forall(( plunit:current_unit(U, M, Super, Options), \+ memberchk(U, Before) ),
           unit(Out, Dir/Base, U, M, Super, Options, Abs)).

% The ordinal and sanitized name must be identical for both uses.
entry(Dir/Base, U, M, UnitOptions, Name, Line, Options, M2:Goal) :-
    clause(M:'unit test'(Id, Line, Options0, M2:Goal), true),
    flag(test_number, N, N + 1),
    append_options(UnitOptions, Options0, Options),
    term_to_atom(Id, NameA), sane(NameA, NameS), sane(U, US),
    format(atom(Name), '~w__~w__~w__~w__~w.pl', [Dir, Base, US, N, NameS]).

unit(catalog(S), File, U, M, _, UnitOptions, _) :- !,
    flag(test_number, _, 0),
    forall(entry(File, U, M, UnitOptions, Name, Line, Options, _),
           ( findall(F,(member(O, Options),functor(O,F,_)),Flags),
             format(S,'~w\t~w\t~w\t~w~n',[Name, U, Line, Flags]) )).
unit(Out, File, U, M, Super, UnitOptions, Abs) :-
    helpers([M, Super], Abs, Decls, Clauses),
    libraries([M, Super], Libraries),
    flag(test_number, _, 0),
    forall(entry(File, U, M, UnitOptions, Name, _, Options, M2:Goal),
        ( directory_file_path(Out, Name, Path),
          findall(( Goal :- Body ), clause(M2:Goal, Body), Bodies),
          setup_call_cleanup(open(Path, write, S, [encoding(utf8)]),
              write_test(S, Libraries, Decls, Clauses, Options, Goal, Bodies), close(S)) )).

append_options(U, T, O) :- to_list(U, UL), to_list(T, TL), append(UL, TL, O).
to_list(L, L) :- is_list(L), !.
to_list(X, [X]).
sane(A, S) :- atom_chars(A, Cs), findall(D, ( member(C, Cs), ( char_type(C, csym), char_code(C, K), K < 128 -> D = C ; D = '_' ) ), Ds0),
    length(Ds0, L), ( L > 40 -> length(Ds, 40), append(Ds, _, Ds0) ; Ds = Ds0 ), atom_chars(S, Ds).

% The predicates the test's module and the module above it define in the file.
helpers(Ms, Abs, Decls, Clauses) :-
    findall(M:H, ( member(M, Ms), M \== user, M \== system, current_predicate(_, M:H),
                   \+ predicate_property(M:H, imported_from(_)),
                   functor(H, N, _), \+ sub_atom(N, 0, _, _, 'unit '), \+ sub_atom(N, 0, _, _, '$'),
                   ( predicate_property(M:H, dynamic) -> true ; predicate_property(M:H, file(Abs)) ) ), Hs0),
    sort(Hs0, Hs),
    findall(D, ( member(M:H, Hs), functor(H, N, A), declared(M:H, N/A, D) ), Decls),
    findall(( H :- B ), ( member(M:H, Hs), catch(clause(M:H, B), _, fail) ), Clauses).
declared(H, PI, dynamic(PI)) :- predicate_property(H, dynamic).
declared(H, PI, table(PI)) :- predicate_property(H, tabled), \+ predicate_property(H, dynamic).
declared(_, PI, discontiguous(PI)).

libraries(Ms, Libraries) :-
    findall(L, ( member(M, Ms), M \== user, current_predicate(_, M:H), predicate_property(M:H, imported_from(I)),
                 I \== system, module_property(I, file(F)), library_name(F, L) ), Ls0),
    sort(Ls0, Ls1), subtract(Ls1, [plunit], Libraries).
library_name(F, L) :-
    file_name_extension(P, _, F),
    ( sub_atom(P, _, _, A, '/library/dcg/') -> sub_atom(P, _, A, 0, B), atom_concat('dcg/', B, L)
    ; sub_atom(P, _, _, A, '/library/'), sub_atom(P, _, A, 0, L) ), !.

write_test(S, Libraries, Decls, Clauses, Options, Goal, Bodies) :-
    forall(member(L, Libraries), out(S, (:- catch(use_module(library(L)), _, true)))),
    forall(member(D, Decls), out(S, (:- D))),
    forall(member(C, Clauses), clause_out(S, C)),
    forall(member(C, Bodies), clause_out(S, C)),
    out(S, the_test(Options, Goal)),
    forall(runner(C), clause_out(S, C)),
    out(S, (:- initialization('$cetta_test_entry'))).
clause_out(S, ( H :- true )) :- !, out(S, H).
clause_out(S, C) :- out(S, C).
out(S, T) :-
    \+ \+ ( numbervars(T, 0, _, [singletons(true)]),
            write_term(S, T, [quoted(true), ignore_ops(true), numbervars(true)]), write(S, '.\n') ).

:- dynamic runner/1.
load_runner :-
    prolog_load_context(directory, D), atom_concat(D, '/runner.pl', F),
    open(F, read, S), repeat, read_term(S, T, [module(system)]),
    ( T == end_of_file -> !, close(S)
    ; ( T = (H :- B) -> true ; H = T, B = true ), assertz(runner((H :- B))), fail ).
:- load_runner.
