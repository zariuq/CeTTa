/* Texts that are written for another Prolog. */
:- module(prolog_dialect, [exists_source/1, source_exports/2, expects_dialect/1]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(lists), [member/2]).

/* given_back(File, Dialect): the dialect from before File, which is back when File has been loaded. */
:- dynamic given_back/2.

/* expects_dialect(+Dialect): the rest of the file is written for Dialect. If there is a library
 * dialect/Dialect, its predicates are for the module that is being loaded. */
expects_dialect(Dialect) :-
    must_be(atom, Dialect), current_prolog_flag(emulated_dialect, Before),
    (   prolog_load_context(source, File), \+ given_back(File, _)
    ->  asserta(given_back(File, Before)), initialization(prolog_dialect:give_back(File))
    ;   true
    ),
    (   Dialect \== swi, Library = library(dialect/Dialect), exists_source(Library)
    ->  ( prolog_load_context(module, Module) -> true ; Module = user ),
        set_prolog_flag(emulated_dialect, swi), use_module(Module:Library)
    ;   true
    ),
    set_prolog_flag(emulated_dialect, Dialect).
give_back(File) :- retract(given_back(File, Dialect)), !, set_prolog_flag(emulated_dialect, Dialect).

/* source_exports(+Source, ?Export): what the first sentence of the text exports. Nothing is loaded. */
source_exports(Source, Export) :-
    absolute_file_name(Source, File, [file_type(prolog), access(read), file_errors(fail)]),
    setup_call_cleanup(open(File, read, In), first_term(In, Term), close(In)),
    Term = (:- module(_, Exports)), is_list(Exports),
    ( ground(Export) -> memberchk(Export, Exports) ; member(Export, Exports) ).
first_term(In, Term) :-
    ( peek_string(In, 2, "#!") -> skip(In, 0'\n) ; true ),
    catch(read_term(In, Term, []), error(syntax_error(_), _), fail).
