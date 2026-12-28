/* A program is read clause by clause, and what looks like a slip in it is worth
 * a warning, as far as the checks of style are switched on. */
:- module(system_reading, [read_clause/3, style_check/1, '$style_check'/2, '$singleton_warning'/2]).
:- multifile prolog:message//1.

/* read_clause(+Stream, -Clause, +Options): what is no term is reported and
 * passed over, unless syntax_errors(_) says otherwise. */
read_clause(Stream, Clause, Options) :-
    readable(Stream),
    '$option_values'(Options,
                     [ syntax_errors-atom, variable_names-any, subterm_positions-any,
                       term_position-any, comments-any, process_comment-bool, var_prefix-atom,
                       unicode_atoms-atom ],
                     [Errors0,Names,Places,Position,Comments,Process,Prefix,Unicode], read_clause/3),
    (   ( var(Prefix) ; Prefix == true ; Prefix == false ) -> true
    ;   wrong(domain_error(var_prefix, Prefix))
    ),
    (   Process \== false, var(Comments), hooked -> Hook = true ; Hook = false   ),
    after_error(Errors0, Hook, Errors),
    (   given(Places, _) -> Asked1 = [subterm_positions(Places1)] ; Asked1 = []   ),
    (   Hook == false, var(Comments) -> Asked2 = Asked1 ; Asked2 = [comments(Comments1)|Asked1]   ),
    (   var(Prefix) -> Asked3 = Asked2 ; Asked3 = [var_prefix(Prefix)|Asked2]   ),
    (   var(Unicode) -> Asked = Asked3 ; Asked = [unicode_atoms(Unicode)|Asked3]   ),
    '$current_source_module'(Module),
    sentence(Stream, Errors,
             [ module(Module), variable_names(Bindings), singletons(Once),
               term_position(Position1)|Asked ], Read),
    Clause = Read,
    (   given(Names, Bindings0) -> Bindings0 = Bindings, Shown = Bindings ; Shown = []   ),
    (   given(Places, Places0) -> Places0 = Places1 ; true   ),
    single(Once, Read, Stream, Position1),
    (   given(Position, Position0) -> Position0 = Position1 ; true   ),
    (   given(Comments, Comments0) -> Comments0 = Comments1 ; true   ),
    (   Hook == true, Comments1 \== []
    ->  \+ \+ ignore(prolog:comment_hook(Comments1, Position1, Read, Shown))
    ;   true
    ).

given(Option, Value) :- nonvar(Option), Option = given(Value).

readable(Stream) :-
    catch(line_count(Stream, _), error(Formal, _), wrong(Formal)),
    (   stream_property(Stream, input) -> true
    ;   throw(error(permission_error(read, stream, Stream),
                    context(system:read_clause/3, 'requested stream has wrong mode')))
    ).

wrong(Formal) :- throw(error(Formal, context(system:read_clause/3, _))).

hooked :- predicate_property(prolog:comment_hook(_,_,_,_), number_of_clauses(N)), N > 0.

/* Comments that a hook gets belong to what was read, so an error ends it. */
after_error(Given, Hook, Errors) :-
    (   ( var(Given) ; Given == dec10 ) -> ( Hook == true -> Errors = fail ; Errors = dec10 )
    ;   Errors = Given
    ).

sentence(Stream, Errors, Options, Read) :-
    catch(read_term(Stream, Read0, [syntax_errors(error)|Options]),
          error(Formal, Context), true),
    (   var(Formal) -> Read = Read0
    ;   Formal \= syntax_error(_) -> wrong(Formal)
    ;   Errors == error -> throw(error(Formal, Context))
    ;   Errors \== quiet,
        told_at(none, error, error(Formal, Context)),
        Errors == dec10,
        sentence(Stream, Errors, Options, Read)
    ).

/* The variables that occur once and have no name that says so. The message has
 * the place of the clause in the file. */
single(Once, Read, Stream, Position) :-
    (   unmarked(Once, Names), Names \== [], '$style'(On, On), On /\ 2 =\= 0
    ->  (   stream_property(Stream, file_name(File))
        ->  stream_position_data(line_count, Position, Line),
            told_at(File:Line, warning, singletons(Read, Names))
        ;   print_message(warning, singletons(Read, Names))
        )
    ;   true
    ).

/* The place that a message shows, if it has none of its own. */
told_at(Place, Kind, Message) :-
    (   nb_current('$reading', Before) -> true ; Before = []   ),
    b_setval('$reading', Place),
    print_message(Kind, Message),
    b_setval('$reading', Before).

% An explicit singletons(warning) is independent of the file style flags.
'$singleton_warning'(Read, Once) :-
    unmarked(Once, Names),
    ( Names == [] -> true ; print_message(warning, singletons(Read, Names)) ).

unmarked([], []).
unmarked([Name=_|Once], Names) :-
    (   sub_atom(Name, 0, _, _, '_'), \+ ( sub_atom(Name, 1, 1, _, Next), char_type(Next, lower) )
    ->  Names = Names1
    ;   Names = [Name|Names1]
    ),
    unmarked(Once, Names1).

/* '$style_check'(-Old, +New): the checks that are on, as one number, to be
 * given back later. */
'$style_check'(Old, New) :- '$style'(On, On), Old = On, integer(New), '$style'(_, New).

/* style_check(+Spec): +Style, -Style, ?(Style), or a list of them. The engine
 * keeps the checks that are on as the sum of their numbers and puts them back
 * at the end of a file that is loaded. */
style_check(Spec) :-
    (   var(Spec) -> throw(error(instantiation_error, _))
    ;   Spec == [] -> true
    ;   Spec = [First|Rest] -> style_check(First), style_check(Rest)
    ;   Spec = +(Style) -> checked(Style, N), '$style'(On, On), On1 is On \/ N, '$style'(_, On1)
    ;   Spec = -(Style) -> checked(Style, N), '$style'(On, On), On1 is On /\ \ N, '$style'(_, On1)
    ;   Spec = ?(Style) -> '$style'(On, On), style(Style, N), On /\ N =\= 0
    ;   throw(error(type_error('+|-|?(Flag)', Spec), _))
    ).

style(atom, 1).
style(singleton, 2).
style(discontiguous, 4).
style(charset, 8).
style(no_effect, 16).
style(var_branches, 32).

checked(Style, N) :-
    (   style(Style, N0) -> N = N0 ; throw(error(domain_error(style_name, Style), _))   ),
    (   Style == atom -> print_message(warning, decl_no_effect(style_check(atom))) ; true   ).

prolog:message(decl_no_effect(Declaration)) -->
    [ 'Deprecated declaration has no effect: ~p'-[Declaration] ].
