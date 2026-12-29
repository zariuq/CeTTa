/* Where a clause stands in its file, how its parts are laid out there, and
 * what the text calls its variables. */
:- module(prolog_clause, [clause_info/4, clause_info/5, initialization_layout/4,
                          predicate_name/2, clause_name/2, '$stored_form'/4]).
:- autoload(library(error)).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(option)).
:- autoload(library(occurs), [occurrences_of_var/3]).

:- multifile unify_goal/5, open_source/2, make_varnames_hook/5.
:- dynamic unify_goal/5, open_source/2, make_varnames_hook/5.
:- meta_predicate predicate_name(:, -).

/* clause_info(+Clause, -File, -Layout, -Slots, +Options): the clause is read
 * again from its place in the file. Layout has the places of its parts as the
 * option subterm_positions of read_term/2 gives them, but for the clause as
 * it was stored. Slots is varnames(Name, ...) with a name for each argument
 * and then for each other variable that occurs more than once, '_' if it has
 * none. Fails if the text is not there or says something else. Options are
 * variable_names(-Names), head(-Head) and body(-Body). */
clause_info(Clause, File, Layout, Slots) :- clause_info(Clause, File, Layout, Slots, []).

clause_info(Clause, File, Layout, Slots, Options) :-
    must_be(nonvar, Clause),
    clause_property(Clause, file(File)),
    clause_property(Clause, line_count(Line)),
    clause_property(Clause, module(Source)),
    clause_property(Clause, predicate(Module:Name/Arity)),
    functor(Head, Name, Arity),
    clause(Module:Head, Body, Clause), !,
    read_at(File, Line, Source, Read, Place, Names),
    (   ( Text = Read, Place0 = Place ; expanded(Read, Place, Source, Text, Place0) ),
        ( Stored = Text, Place1 = Place0 ; '$stored_form'(Text, Place0, Stored, Place1) ),
        clause_layout(Stored, Head, Body, Module, Source, Place1, Layout)
    ->  true
    ),
    ( nonvar(Read), Read = (_ --> _) -> Kind = grammar ; Kind = clause ),
    slots(Read, (Head :- Body), Kind, Names, Slots),
    ( option(variable_names(Names1), Options) -> Names1 = Names ; true ),
    ( option(head(Head1), Options) -> Head1 = Module:Head ; true ),
    ( option(body(Body1), Options) -> Body1 = Body ; true ).

/* The term that begins on a line of a file. Places count characters from the
 * beginning of the file. */
read_at(File, Line, Module, Term, Place, Names) :-
    setup_call_cleanup(
        ( open_source(File, Stream) -> true ; catch(open(File, read, Stream), error(_, _), fail) ),
        ( to_line(Line, Stream),
          catch(read_term(Stream, Term, [ subterm_positions(Place), variable_names(Names),
                                          module(Module), syntax_errors(error)]),
                error(syntax_error(_), _), fail)
        ),
        close(Stream)).

to_line(Line, Stream) :-
    line_count(Stream, Now),
    (   Now >= Line -> true
    ;   skip(Stream, 0'\n), \+ at_end_of_stream(Stream), to_line(Line, Stream)
    ).

/* What the text became when it was loaded. */
expanded(Read, Place, Module, Clause, Place1) :-
    setup_call_cleanup('$set_source_module'(Old, Module),
                       catch(expand_term(Read, Place, Terms, Places), _, fail),
                       '$set_source_module'(Old)),
    (   is_list(Terms)
    ->  member(Clause, Terms), Clause \= (:- _),
        ( ( Terms = [_] ; Terms = [(:- _), _] ) -> Place1 = Places ; true )
    ;   Clause = Terms, Place1 = Places
    ).

/* '$stored_form'(+Text, +Place, -Stored, -Places): a clause of a program text as it is stored,
 * with the places of its parts. The head takes over what the first goals unify with the variables
 * that stand in it and nowhere else. These variables are then bound in Text, too. */
'$stored_form'((Head :- Body0), Place, (Head :- Body), Places) :-
    ( parts(Place, [HeadPlace, BodyPlace0], [HeadPlace, BodyPlace], Places) -> true ; true ),
    term_singletons(Head-Body0, Singletons),
    equations(Body0, Singletons, Simplified),
    (   Simplified \== Body0, Body = Simplified, BodyPlace = BodyPlace0
    ;   current_prolog_flag(optimise_unify, true),
        left(Simplified, BodyPlace0, Head-Simplified, Left, LeftPlace, Moved, [], first, _),
        Moved \== [],
        ( Left == moved -> Body = true, BodyPlace = BodyPlace0 ; Body = Left, BodyPlace = LeftPlace ),
        maplist(call, Moved)
    ).

% Private equations turn into true in every compiled goal position,
% even past a call or inside a branch. Determine singleton status
% once, before eliminating anything. Data and meta arguments are opaque.
equations(Goal, _, Goal) :- var(Goal), !.
equations(X=Y, Singletons, Goal) :- !,
    (   ( var(X), X == Y ; same_member(X, Singletons) ; same_member(Y, Singletons) )
    ->  Goal = true
    ;   Goal = (X=Y)
    ).
equations(M:G, Vars, M:R) :- !, equations(G, Vars, R).
equations($(G), Vars, $(R)) :- !, equations(G, Vars, R).
equations(Goal, Vars, Out) :-
    compound(Goal), arg(1, Goal, _), functor(Goal, Name, Arity), functor(Out, Name, Arity),
    control(Goal, Goals, Out, Results), !,
    equations_list(Goals, Vars, Results).
equations(Goal, _, Goal).

equations_list([], _, []).
equations_list([G|Gs], Vars, [R|Rs]) :-
    equations(G, Vars, R), equations_list(Gs, Vars, Rs).

/* What is left of a goal, and MOVED if nothing is. After a goal of another kind the later ones are
 * no longer the first ones of the body. */
left(Goal, Place, Clause, Left, LeftPlace, Moved0, Moved, State0, State) :-
    inside(Place, Inner, LeftPlace, InnerPlace), !,
    left(Goal, Inner, Clause, Left, InnerPlace, Moved0, Moved, State0, State).
left(Goal, Place, _, Goal, Place, Moved, Moved, _, later) :- var(Goal), !.
left((A0, B0), Place, Clause, Left, LeftPlace, Moved0, Moved, State0, State) :- !,
    ( parts(Place, [PlaceA0, PlaceB0], [PlaceA, PlaceB], Both) -> true ; true ),
    left(A0, PlaceA0, Clause, A, PlaceA, Moved0, Moved1, State0, State1),
    (   State1 == first -> left(B0, PlaceB0, Clause, B, PlaceB, Moved1, Moved, first, State)
    ;   B = B0, PlaceB = PlaceB0, Moved = Moved1, State = State1
    ),
    (   A == moved -> Left = B, LeftPlace = PlaceB
    ;   B == moved -> Left = A, LeftPlace = PlaceA
    ;   Left = (A, B), LeftPlace = Both
    ).
left(true, Place, _, true, Place, Moved, Moved, State, State) :- !.
left(X = Y, Place, Clause, Left, Place, Moved0, Moved, State, State) :- !,
    (   ( moves(X, Y, Clause) ; moves(Y, X, Clause) ) -> Left = moved, Moved0 = [X = Y|Moved]
    ;   Moved = Moved0, Left = (X = Y)
    ).
left(Goal, Place, _, Goal, Place, Moved, Moved, _, later).

moves(V, Term, Head-Body) :-
    var(V), nonvar(Term), Head =.. [_|Args], same_member(V, Args), comes(V, Head-Body, 2).
comes(V, Clause, N) :- var(V), occurrences_of_var(V, Clause, N).

clause_layout(Clause, Head, Body, Module, Source, Place, Layout) :-
    inside(Place, Inner, Layout, InnerLayout), !,
    clause_layout(Clause, Head, Body, Module, Source, Inner, InnerLayout).
% A matching rule stores the guard before the commit. The commit's
% source range is the arrow itself. Keep this location when the first
% equations of the guard have become part of the stored head.
clause_layout((Left => Goals), Head, Body, Module, Source, Place, Layout) :- !,
    (   nonvar(Left), Left = (Pattern,Guard)
    ->  Place = term_position(Begin,End,From,To,[Header,Rest]),
        parts(Header,[Pat,Check],_,_),
        Committed = term_position(From,End,From,To,[From-To,Rest]),
        WithGuard = term_position(Begin,End,From,To,[Check,Committed]),
        Rule = (Pattern :- Guard, !, Goals),
        Position = term_position(Begin,End,From,To,[Pat,WithGuard]),
        ( Stored = Rule, Places = Position ; '$stored_form'(Rule,Position,Stored,Places) ),
        clause_layout(Stored,Head,Body,Module,Source,Places,Layout)
    ;   clause_layout((Left :- Goals), Head, Body, Module, Source, Place, Layout)
    ).
clause_layout((Head0 :- Body0), Head, Body, Module, Source, Place, Layout) :- !,
    parts(Place, [HeadPlace, BodyPlace], [HeadLayout, BodyLayout], Layout),
    head_layout(Head0, Head, Module, Source, HeadPlace, HeadLayout),
    body_layout(Body0, Body, Source, BodyPlace, BodyLayout), !.
clause_layout(Head0, Head, true, Module, Source, Place, Layout) :-
    head_layout(Head0, Head, Module, Source, Place, Layout).

head_layout(Head0, Head, Module, Source, Place, Layout) :-
    (   nonvar(Head0), Head0 = Inner:Head1
    ->  Inner == Module,
        parts(Place, [Name, Place1], [Name, Layout1], Layout),
        alike(Head1, Head), Layout1 = Place1
    ;   Module == Source,
        alike(Head0, Head), Layout = Place
    ).

/* Parentheses stay where they are around the same term. */
inside(Place, Inner, parentheses_term_position(From, To, Layout), Layout) :-
    nonvar(Place), Place = parentheses_term_position(From, To, Inner).

/* The places of the arguments of a term, and the term's own with others. */
parts(Place, Args0, Args, Layout) :-
    (   nonvar(Place), Place = term_position(From, To, FunctorFrom, FunctorTo, Args0)
    ->  Layout = term_position(From, To, FunctorFrom, FunctorTo, Args)
    ;   var(Place)
    ).

/* body_layout(+Read, +Stored, +Module, +Place, -Layout): the ways in which a
 * body is stored that differ from the text: a variable is called, an operator
 * bar is a semicolon, conjunctions lean to the right, and a goal belongs to
 * the module that is given before it. */
body_layout(Goal, Body, _, Place, Layout) :- var(Goal), !,
    (   nonvar(Body), Body = call(Goal1), Goal1 == Goal
    ->  ( nonvar(Place), Place = From-To -> Layout = term_position(From, To, From, To, [Place]) ; true )
    ;   Goal = Body, Layout = Place
    ).
body_layout(Goal, Body, _, Place, Layout) :-
    Goal = Inner:_, var(Inner), nonvar(Body), Body = call(Goal1), alike(Goal, Goal1), !,
    (   compound(Place), arg(1, Place, From), arg(2, Place, To)
    ->  Layout = term_position(From, To, From, To, [Place])
    ;   true
    ).
body_layout(Goal, Body, Module, Place, Layout) :-
    inside(Place, Inner, Layout, InnerLayout),
    body_layout(Goal, Body, Module, Inner, InnerLayout).
body_layout(true, true, _, Place, From-To) :-
    nonvar(Place), Place = term_position(From, To, _, _, [_,_]).
body_layout(Goal, Body, Module, Place, Layout) :-
    control(Goal, Goals, Body, Bodies),
    parts(Place, Places, Layouts, Layout),
    body_layouts(Goals, Bodies, Module, Places, Layouts).
body_layout(Goal, Body, Module, Place, Layout) :-
    nonvar(Body), Body = (_, _), Goal = (_, _),
    conjunction(Goal, Place, Goals, []),
    Goals = [First-_|_], Goal = (First0, _), First0 \== First,
    right_leaning(Goals, Body, Module, Layout).
body_layout(Goal0, Body, Module, Place, Layout) :-
    Goal0 = Inner:Goal, atom(Inner),
    (   nonvar(Body), Body = Inner1:Body1, Inner1 == Inner
    ->  parts(Place, [Name, Place1], [Name, Layout1], Layout),
        body_layout(Goal, Body1, Inner, Place1, Layout1)
    ;   parts(Place, [_, Place1], _, _),
        body_layout(Goal, Body, Inner, Place1, Layout)
    ).
body_layout(Goal, Body, Module, Place, Layout) :-
    unify_goal(Goal, Body, Module, Place, Layout).
body_layout(Goal, Body, _, Place, Place) :- alike(Goal, Body).
body_layout(Goal, Body, Module, Place, term_position(0, 0, 0, 0, [0-0, Layout])) :-
    nonvar(Body), Body = Owner:Body1, Goal \= _:_,
    Owner == Module,
    body_layout(Goal, Body1, Module, Place, Layout).

body_layouts([], [], _, [], []).
body_layouts([Goal|Goals], [Body|Bodies], Module, [Place|Places], [Layout|Layouts]) :-
    body_layout(Goal, Body, Module, Place, Layout),
    body_layouts(Goals, Bodies, Module, Places, Layouts).

control((A, B), [A, B], Body, [C, D]) :- nonvar(Body), Body = (C, D).
control((A ; B), [A, B], Body, [C, D]) :- nonvar(Body), Body = (C ; D).
control((A -> B), [A, B], Body, [C, D]) :- nonvar(Body), Body = (C -> D).
control((A *-> B), [A, B], Body, [C, D]) :- nonvar(Body), Body = (C *-> D).
control((\+ A), [A], Body, [C]) :- nonvar(Body), Body = (\+ C).
control('|'(A, B), [A, B], Body, [C, D]) :- nonvar(Body), ( Body = (C ; D) ; Body = '|'(C, D) ), !.

conjunction(Goal, Place, Goals, Rest) :-
    nonvar(Place), Place = parentheses_term_position(_, _, Inner), nonvar(Goal), Goal = (_, _), !,
    conjunction(Goal, Inner, Goals, Rest).
conjunction(Goal, Place, Goals, Rest) :-
    nonvar(Goal), Goal = (A, B), !,
    ( parts(Place, [PlaceA, PlaceB], _, _) -> true ; true ),
    conjunction(A, PlaceA, Goals, Goals1),
    conjunction(B, PlaceB, Goals1, Rest).
conjunction(Goal, Place, [Goal-Place|Rest], Rest).

right_leaning([Goal-Place], Body, Module, Layout) :- !, body_layout(Goal, Body, Module, Place, Layout).
right_leaning([Goal-Place|Goals], Body, Module, term_position(0, 0, 0, 0, [Layout, Layouts])) :-
    nonvar(Body), Body = (First, Rest),
    body_layout(Goal, First, Module, Place, Layout),
    right_leaning(Goals, Rest, Module, Layouts).

/* As =, but a text in double quotes may have become codes or characters. */
alike(X, Y) :- X = Y, !.
alike(X, Y) :- string(X), !, is_list(Y), ( string_codes(X, Y) -> true ; string_chars(X, Y) ).
alike(X, Y) :-
    compound(X), compound(Y),
    compound_name_arguments(X, Name, Xs),
    compound_name_arguments(Y, Name, Ys),
    maplist(alike, Xs, Ys).

/* The arguments have the first slots. One that is a variable met before, or
 * no variable, leaves its slot without a name. */
slot_offsets(Head, Body, Variables, Offsets) :-
    Head =.. [_|Args],
    argument_slots(Args, [], Own),
    term_variables(Head-Body, All),
    term_singletons(Head-Body, Single),
    append(Single, Own, Passed),
    others(All, Passed, Others),
    append(Own, Others, Variables),
    numbered(Variables, 0, Offsets).

slots(Read, (Head :- Body), Kind, Names, Slots) :-
    slot_offsets(Head, Body, Variables, Offsets),
    (   make_varnames_hook(Read, (Head :- Body), Offsets, Names, Slots) -> true
    ;   maplist(variable_name(Names), Variables, Found0),
        (   Kind == grammar, functor(Head, _, Arity), Plain is Arity-2, length(Before, Plain),
            append(Before, [_, _|After], Found0)
        ->  append(Before, ['<DCG_list>', '<DCG_tail>'|After], Found)
        ;   Found = Found0
        ),
        Slots =.. [varnames|Found]
    ).

argument_slots([], _, []).
argument_slots([Arg|Args], Seen, [Slot|Slots]) :-
    ( var(Arg), \+ same_member(Arg, Seen) -> Slot = Arg ; Slot = none ),
    term_variables(Arg-Seen, Seen1),
    argument_slots(Args, Seen1, Slots).

others([], _, []).
others([V|Vs], Passed, Others) :-
    ( same_member(V, Passed) -> Others = Others1 ; Others = [V|Others1] ),
    others(Vs, Passed, Others1).

numbered([], _, []).
numbered([V|Vs], N, Offsets) :-
    ( var(V) -> Offsets = [N=V|Offsets1] ; Offsets = Offsets1 ),
    N1 is N+1,
    numbered(Vs, N1, Offsets1).

variable_name(Names, Variable, Name) :-
    (   var(Variable), member(Name0=Named, Names), Named == Variable -> Name = Name0
    ;   Name = '_'
    ).

same_member(X, List) :- member(Y, List), X == Y, !.

/* initialization_layout(+File:Line, ?Goal, -Read, -Layout): the goal of the
 * initialization directive on that line and where it stands. */
initialization_layout(File:Line, Goal, Read, Layout) :-
    read_at(File, Line, user, Directive, Place, _),
    Directive = (:- initialization(Read)),
    parts(Place, [Place1], _, _),
    parts(Place1, [Place2], _, _),
    ( nonvar(Goal), Goal = Module:Plain, atom(Module) -> true ; Plain = Goal ),
    body_layout(Read, Plain, user, Place2, Layout), !.

/* predicate_name(:Head, -Name): Module:Name/Arity as a string, without the
 * module if it is user or one of the system. */
predicate_name(Module0:Head0, Text) :-
    strip_module(Module0:Head0, Module, Head),
    must_be(nonvar, Head),
    functor(Head, Name, Arity),
    (   ( Module == user ; module_property(Module, class(Class)), Class \== user )
    ->  format(string(Text), '~q/~w', [Name, Arity])
    ;   format(string(Text), '~q:~q/~w', [Module, Name, Arity])
    ).

/* clause_name(+Clause, -Name): the clause by its number. */
clause_name(Clause, Text) :-
    clause_property(Clause, predicate(Module:Name/Arity)), !,
    (   nth_clause(_, N, Clause)
    ->  functor(Head, Name, Arity),
        predicate_name(Module:Head, Predicate),
        ordinal(N, Suffix),
        format(string(Text), '~d-~w clause of ~w', [N, Suffix, Predicate])
    ;   format(string(Text), 'erased clause from ~q:~q/~w', [Module, Name, Arity])
    ).
clause_name(Clause, _) :-
    must_be(nonvar, Clause),
    type_error(db_reference, Clause).

ordinal(1, st) :- !.
ordinal(2, nd) :- !.
ordinal(_, th).
