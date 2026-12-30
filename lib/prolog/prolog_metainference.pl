/* Which arguments of a predicate are goals, found in its clauses where nobody has declared it. */
:- module(prolog_metainference, [infer_meta_predicate/2, inferred_meta_predicate/2]).
:- autoload(library(lists), [append/3, member/2]).
:- meta_predicate infer_meta_predicate(:, -), inferred_meta_predicate(:, ?).

/* inferred(Module, Head, Specification) holds what was found. While predicates are looked at, there are
 * looking(Module, Head) for those that wait, since a predicate that calls itself tells nothing new
 * there, and nothing(Module, Head) for those without goals. */
:- dynamic inferred/3, looking/2, nothing/2.

/* inferred_meta_predicate(:Head, ?Specification): what has been found so far. */
inferred_meta_predicate(Module:Head, Specification) :- inferred(Module, Head, Specification).

/* infer_meta_predicate(:Head, -Specification): the arguments have the marks of meta_predicate/1, and *
 * where nothing is known. What has no clauses that one may see is an error. */
infer_meta_predicate(Goal, Specification) :-
    start,
    (   inferred_for(Goal, Found) -> Specification = Found
    ;   strip_module(Goal, Module, Head),
        ( callable(Head) -> functor(Head, Name, Arity), functor(General, Name, Arity) ; General = Head ),
        clause(Module:General, _), fail
    ).
start :- retractall(nothing(_, _)), retractall(looking(_, _)).

inferred_for(Goal0, Specification) :-
    strip_module(Goal0, Module0, Head0), callable(Head0),
    functor(Head0, Name, Arity), Arity > 0, functor(Head, Name, Arity),
    ( predicate_property(Module0:Head, imported_from(Home)) -> Module = Home ; Module = Module0 ),
    (   inferred(Module, Head, Known) -> Specification = Known
    ;   \+ nothing(Module, Head), \+ looking(Module, Head),
        (   assertz(looking(Module, Head)), found(Module, Head, Found)
        ->  retractall(looking(Module, Head)), assertz(inferred(Module, Head, Found)),
            Specification = Found
        ;   retractall(looking(Module, Head)), assertz(nothing(Module, Head)), fail
        )
    ).

found(Module, Head, Specification) :- predicate_property(Module:Head, built_in), !,
    predicate_property(Module:Head, meta_predicate(Declared)),
    Declared =.. [Name|Marks0], without_inputs(Marks0, Marks), Specification =.. [Name|Marks].
found(Module, Head, Specification) :-
    functor(Head, Name, Arity), length(Marks0, Arity), all_unknown(Marks0),
    findall(Marks,
            ( catch(clause(Module:Head, Body), _, fail), marks(Head, Body, Module, Marks) ),
            All),
    merged(All, Marks0, Marks), member(Mark, Marks), ( calls(Mark) ; Mark == (:) ), !,
    Specification =.. [Name|Marks].
without_inputs([], []).
without_inputs([Mark0|Marks0], [Mark|Marks]) :-
    ( Mark0 == (+) -> Mark = (*) ; Mark = Mark0 ), without_inputs(Marks0, Marks).
all_unknown([]).
all_unknown([*|Marks]) :- all_unknown(Marks).
merged([], Marks, Marks).
merged([Marks1|All], Marks0, Marks) :- both(Marks1, Marks0, Marks2), merged(All, Marks2, Marks).
both([], [], []).
both([A|As], [B|Bs], [C|Cs]) :- one(A, B, C), both(As, Bs, Cs).

/* Two marks for one argument. A goal that is called in two ways gets a module only. */
one(A, B, C) :-
    (   A == B -> C = A
    ;   B == (*) -> C = A
    ;   A == (*) -> C = B
    ;   calls(A), calls(B) -> C = (:)
    ;   ( calls(A) ; A == (:) ) -> C = A
    ;   ( calls(B) ; B == (:) ) -> C = B
    ;   C = (?)
    ).
calls(Mark) :- ( integer(Mark) -> true ; Mark == (^) -> true ; Mark == // ).

/* marks(+Head, +Body, +Module, -Marks) for one clause: how its body uses the arguments of the head. */
marks(Head, Body, Module, Marks) :-
    phrase(uses(Body, Module), Uses), Head =.. [_|Arguments], each_mark(Arguments, Uses, Marks).
each_mark([], _, []).
each_mark([Argument|Arguments], Uses, [Mark|Marks]) :-
    (   var(Argument) -> mark(Uses, Argument, *, Mark)
    ;   Argument = _:_ -> Mark = (:)
    ;   Mark = (*)
    ),
    each_mark(Arguments, Uses, Marks).
mark([], _, Mark, Mark).
mark([Variable-Mark1|Uses], Argument, Mark0, Mark) :-
    ( Variable == Argument -> one(Mark1, Mark0, Mark2) ; Mark2 = Mark0 ),
    mark(Uses, Argument, Mark2, Mark).

/* uses(+Goal, +Module) lists the variables that Goal passes on, each with its mark. */
uses(Goal, _) --> { var(Goal) }, !, [Goal-0].
uses(Module:Goal, _) --> !, ( { atom(Module) } -> uses(Goal, Module) ; [] ).
uses((A, B), Module) --> !, uses(A, Module), uses(B, Module).
uses((A ; B), Module) --> !, uses(A, Module), uses(B, Module).
uses((A -> B), Module) --> !, uses(A, Module), uses(B, Module).
uses((A *-> B), Module) --> !, uses(A, Module), uses(B, Module).
uses(X = Y, _) --> { var(X), var(Y), ! , X = Y }, [].
uses(Goal, Module) -->
    { callable(Goal), marks_of(Module:Goal, Specification) }, !,
    { Goal =.. [_|Arguments], Specification =.. [_|Marks] }, each_use(Arguments, Marks, Module).
uses(_, _) --> [].
each_use([], [], _) --> [].
each_use([Argument|Arguments], [Mark|Marks], Module) -->
    (   { var(Argument) } -> ( { Mark == (*) } -> [] ; [Argument-Mark] )
    ;   { calls(Mark), called_with(Mark, Argument, Goal) } -> uses(Goal, Module)
    ;   []
    ),
    each_use(Arguments, Marks, Module).

marks_of(Goal, Specification) :- predicate_property(Goal, meta_predicate(Specification)), !.
marks_of(Goal, Specification) :- inferred_for(Goal, Specification).

/* called_with(+Mark, +Closure, -Goal): the goal that a predicate with this mark calls. */
:- public called_with/3, extended/3, inferred_for/2, start/0.
called_with(0, Goal, Goal) :- !.
called_with(^, Goal0, Goal) :- !,
    ( nonvar(Goal0), Goal0 = _^Goal1 -> called_with(^, Goal1, Goal) ; Goal = Goal0 ).
called_with(//, Body, Goal) :- !,
    catch(dcg_translate_rule((x --> Body), (_ :- Goal)), _, fail).
called_with(Number, Closure, Goal) :-
    length(More, Number), extended(Closure, More, Goal).
extended(Module:Closure, More, Module:Goal) :- !, nonvar(Closure), extended(Closure, More, Goal).
extended(Closure, More, Goal) :-
    callable(Closure), Closure =.. [Name|Arguments0], append(Arguments0, More, Arguments),
    Goal =.. [Name|Arguments].
