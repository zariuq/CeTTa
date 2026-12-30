/* What a text can say that is loaded with the option sandboxed(true). The loader asks
 * about each of its sentences, after the expansions, and about each hook that wants to
 * rewrite one. The text can define the predicates of its own module, whatever they do.
 * Its directives and the goals that it starts have to be safe as library(sandbox) says,
 * or to concern nothing but this text. */
:- module(system_sandbox, ['$permitted'/2, '$safely'/1, '$safe_hook'/1]).
:- autoload(library(error), [permission_error/3]).
:- autoload(library(sandbox), [safe_goal/1]).
:- meta_predicate '$safely'(0).

'$safely'(Goal) :- safe_goal(Goal), call(Goal).

/* A hook that is not safe is told, and does not rewrite. Those of the system's own
 * libraries belong to the system. */
'$safe_hook'(Module:Hook) :-
    (   \+ ( nth_clause(Module:Hook, _, Reference), \+ of_system(Reference) ) -> true
    ;   catch(safe_goal(Module:Hook), Error, true),
        ( var(Error) -> true ; print_message(error, Error), fail )
    ).
of_system(Reference) :-
    clause_property(Reference, file(File)),
    '$library_directory'(Library), sub_atom(File, 0, _, _, Library), !.

/* '$permitted'(+Module, +Sentence) */
'$permitted'(Module, Sentence) :-
    (   nonvar(Sentence), ( Sentence = (:- Directive) ; Sentence = (?- Directive) )
    ->  directive(Directive, Module)
    ;   addition(Sentence, Module)
    ).

addition(Sentence, Module) :-
    (   nonvar(Sentence), ( Sentence = (_-->_) ; Sentence = (_==>_) )
    ->  dcg_translate_rule(Sentence, Clause)
    ;   Clause = Sentence
    ),
    (   head(Clause, Left), strip_module(Module:Left, Owner, Head), callable(Head),
        ( Owner \== Module ; sandbox:asked_by_system(Head, Owner) )
    ->  permission_error(assert, sandboxed_clause, Clause)
    ;   true
    ).
head(Clause, Head) :-
    nonvar(Clause),
    (   Clause = (Left:-_) -> Head = Left
    ;   Clause = (Left=>_) -> ( nonvar(Left), Left = (Only,_) -> Head = Only ; Head = Left )
    ;   Head = Clause
    ).

directive(Directive, _) :- var(Directive), !.
directive(Directive, Module) :- sandbox:safe_directive(Module:Directive), !.
directive(Directive, _) :- Directive = _:_, !,
    permission_error(execute, sandboxed_directive, (:- Directive)).
directive(Directive, Module) :- declares(Directive, Names), !,
    ( own(Names, Module) -> true ; permission_error(directive, sandboxed, (:- Directive)) ).
directive(Directive, Module) :- asks(Directive, File), !,
    (   beside(File) -> true
    ;   permission_error(execute, sandboxed_directive, Module:Directive)
    ).
directive(initialization(Goal, When), Module) :- memberchk(When, [main, program, restore, restore_state]), !,
    permission_error(register, initialization(restore), Module:Goal).
directive(Directive, _) :- concerns_text(Directive), !.
directive(Directive, _) :- sandbox:safe_source_directive(Directive), !.
directive(Directive, Module) :- safe_goal(Module:Directive).

declares(dynamic(Names), Names).
declares(discontiguous(Names), Names).
declares(multifile(Names), Names).
declares(public(Names), Names).
declares(thread_local(Names), Names).
declares(volatile(Names), Names).
declares(non_terminal(Names), Names).
declares(meta_predicate(Heads), Heads).
declares(table(Names), Names).

own(Names, _) :- var(Names), !.
own((A,B), Module) :- !, own(A, Module), own(B, Module).
own([A|B], Module) :- !, own(A, Module), own(B, Module).
own(A as _, Module) :- !, own(A, Module).
own(Other:A, Module) :- !, Other == Module, own(A, Module).
own(_, _).

asks(include(File), File).
asks(use_module(File), File) :- File \= library(_).
asks(use_module(File, _), File) :- File \= library(_).
asks(load_files(File, Options), File) :- File \= library(_), Options == [].

/* A file of the same directory or below it. */
beside(File) :-
    atom(File), \+ is_absolute_file_name(File), \+ sandbox:leaves(File),
    \+ sub_atom(File, _, _, _, $), \+ sub_atom(File, 0, _, _, ~).

/* These end with the text, or are checked again when their goal runs. */
concerns_text(initialization(_)).
concerns_text(initialization(_, _)).
concerns_text(encoding(_)).
concerns_text(style_check(_)).
concerns_text(op(_, _, Names)) :-
    nonvar(Names),
    ( Names = [_|_] -> is_list(Names), \+ ( member(Name, Names), \+ atom(Name) ) ; atom(Names) ).
