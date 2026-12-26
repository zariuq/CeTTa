/* What the prompt shows of an answer: names of the query that stand for the
 * same value come together, unbound variables carry the names that they have
 * in the query, and a value that contains itself is cut into equations. */
:- module(system_answers, ['$shown_answer'/4, '$unqualified_goal'/3]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(assoc)).

/* '$shown_answer'(+Bindings, +Query, +Goals, -Shown): Bindings is a list of
 * Name=Value without attributed variables, Query the names that no other
 * variable may take, and Goals a term that is shown with them. Shown is a list
 * of binding(Names, Value, Equations). The variables are bound to the names
 * that are written for them. */
'$shown_answer'(Bindings, Query, Goals, Shown) :-
    groups(Bindings, Groups),
    shown_groups(Groups, Visible),
    (   Visible == [] -> Shown = []
    ;   \+ current_prolog_flag(toplevel_print_factorized, true),
        maplist(arg(2), Visible, Values), acyclic_term(Values)
    ->  maplist(whole, Visible, Shown)
    ;   equations(Visible, Query, Shown)
    ),
    maplist(named, Groups),
    (   names_shown -> others_named(Shown-Goals, Query) ; true   ).

/* Other variables get names only if these are written as names. */
names_shown :-
    \+ current_prolog_flag(toplevel_name_variables, false),
    current_prolog_flag(answer_write_options, Options),
    member(Option, [portray(true), portrayed(true), numbervars(true)]),
    memberchk(Option, Options), !.

whole(group(Names, Value, _), binding(Names, Value, [])).

/* The names of one value, in their order. The value is that of the last one:
 * two terms without end can be equal and look different. */
groups([], []).
groups([Name=Value0|Bindings], [group([Name|Names], Value)|Groups]) :-
    same(Bindings, Value0, Names, Value, Others),
    groups(Others, Groups).

same([], Value, [], Value, []).
same([Name=Value1|Bindings], Value0, Names, Value, Others) :-
    (   Value1 == Value0
    ->  Names = [Name|Names1], same(Bindings, Value1, Names1, Value, Others)
    ;   Others = [Name=Value1|Others1], same(Bindings, Value0, Names, Value, Others1)
    ).

/* The last name of an unbound variable is the one that stands for it, so that
 * there is nothing to say about it alone. */
shown_groups([], []).
shown_groups([group(Names, Value)|Groups], Shown) :-
    (   var(Value) -> append(Others, [Last], Names), visible(Others, Visible)
    ;   visible(Names, Visible), ( last(Visible, Last) -> true ; true )
    ),
    (   Visible == [] -> Shown = Shown1
    ;   Shown = [group(Visible, Value, Last)|Shown1]
    ),
    shown_groups(Groups, Shown1).

visible(Names, Visible) :-
    (   current_prolog_flag(toplevel_print_anon, true) -> Visible = Names
    ;   exclude(anonymous, Names, Visible)
    ).

anonymous(Name) :- sub_atom(Name, 0, _, _, '_').

named(group(Names, Value)) :-
    (   var(Value) -> last(Names, Name), Value = '$VAR'(Name) ; true   ).

/* A variable that is seen once has no name, the others get one that the query
 * does not have. */
others_named(Term, Query) :-
    term_singletons(Term, Single),
    term_variables(Term, Variables),
    name_repeated(Variables, Single, Query, 0),
    maplist(=('$VAR'('_')), Single).

/* The singletons form an ordered subsequence. Assign the other
 * names first, since assigning a name can wake a constraint. */
name_repeated([], _, _, _).
name_repeated([V|Vs], Single, Query, N) :-
    (   Single = [S|Ss], V == S
    ->  name_repeated(Vs, Ss, Query, N)
    ;   other_named(Query, V, N, Next), name_repeated(Vs, Single, Query, Next)
    ).

other_named(Query, Variable, Number0, Number) :-
    Letter is 0'A + Number0 mod 26,
    Round is Number0 // 26,
    (   Round =:= 0 -> format(atom(Name), '_~c', [Letter])
    ;   format(atom(Name), '_~c~d', [Letter, Round])
    ),
    Number1 is Number0+1,
    (   memberchk(Name, Query) -> other_named(Query, Variable, Number1, Number)
    ;   Variable = '$VAR'(Name), Number = Number1
    ).

/* Equations. The values together are a graph of cells. The first value that
 * leads to a cell twice says how the cell is written from then on: by the name
 * of the query if the cell is that value, and by _S1, _S2, ... otherwise. A
 * cell that is not on a cycle gets a name only if sharing is to be shown. */
equations(Groups, Query, Shown) :-
    maplist(arg(2), Groups, Values),
    compound_name_arguments(Term, v, Values),
    graph(Term, Graph),
    state(1, Graph, Whole),
    compound_name_arguments(Whole, _, Numbers),
    empty_assoc(Known), empty_assoc(Built),
    foldl(group_equations(Graph, Query), Groups, Numbers, Shown, c(Known, Built, 1), _).

group_equations(Graph, Query, group(Names, _, Last), Number, binding(Names, Value, Equations),
                c(Known0, Built0, Next0), c(Known, Built, Next)) :-
    empty_assoc(Seen),
    twice([Number], Graph, Known0, Seen, Twice),
    (   current_prolog_flag(toplevel_print_factorized, true) -> Cut = Twice
    ;   foldl(cut, Twice, Known0, Cuts),
        on_cycles(Twice, Graph, Cuts, Cut)
    ),
    (   Cut == [Number]
    ->  put_assoc(Number, Known0, '$VAR'(Last), Known), Next = Next0,
        cell(Number, Graph, Known, Built0, Built, Value), Equations = []
    ;   foldl(numbered(Query), Cut, Known0-Next0, Known-Next),
        (   memberchk(Number, Cut) -> get_assoc(Number, Known, Value), Built1 = Built0
        ;   cell(Number, Graph, Known, Built0, Built1, Value)
        ),
        foldl(equation(Graph, Known), Cut, Equations, Built1, Built)
    ).

cut(Number, Cuts0, Cuts) :- put_assoc(Number, Cuts0, cut, Cuts).

numbered(Query, Number, Known0-Next0, Known-Next) :-
    atom_concat('_S', Next0, Name),
    Next1 is Next0+1,
    (   memberchk(Name, Query) -> numbered(Query, Number, Known0-Next1, Known-Next)
    ;   put_assoc(Number, Known0, '$VAR'(Name), Known), Next = Next1
    ).

equation(Graph, Known, Number, Name=Value, Built0, Built) :-
    get_assoc(Number, Known, Name),
    cell(Number, Graph, Known, Built0, Built, Value).

/* graph(+Term, -Graph): the states of the term in rows, for a term may have
 * more cells than a compound has arguments. */
graph(Term, Graph) :-
    '$term_graph'(Term, States),
    rows(States, Rows),
    compound_name_arguments(Graph, graph, Rows).

rows([], []) :- !.
rows(States, [Row|Rows]) :-
    row(1024, States, First, Rest),
    compound_name_arguments(Row, row, First),
    rows(Rest, Rows).

row(0, States, [], States) :- !.
row(_, [], [], []) :- !.
row(N, [State|States], [State|First], Rest) :- N1 is N-1, row(N1, States, First, Rest).

state(Number, Graph, State) :-
    I is (Number-1) >> 10 + 1, J is (Number-1) /\ 1023 + 1,
    arg(I, Graph, Row), arg(J, Row, State).

/* twice(+Numbers, +Graph, +Known, +Seen, -Twice): the cells that the walk from
 * left to right meets again, in the order in which it does. */
twice([], _, _, _, []).
twice([Number|Numbers], Graph, Known, Seen, Twice) :-
    (   get_assoc(Number, Known, _) -> twice(Numbers, Graph, Known, Seen, Twice)
    ;   get_assoc(Number, Seen, Times)
    ->  (   Times == once
        ->  Twice = [Number|Twice1], put_assoc(Number, Seen, again, Seen1),
            twice(Numbers, Graph, Known, Seen1, Twice1)
        ;   twice(Numbers, Graph, Known, Seen, Twice)
        )
    ;   state(Number, Graph, State),
        (   next(State, Next)
        ->  put_assoc(Number, Seen, once, Seen1),
            append(Next, Numbers, Numbers1),
            twice(Numbers1, Graph, Known, Seen1, Twice)
        ;   twice(Numbers, Graph, Known, Seen, Twice)
        )
    ).

/* A variable that has a name already is no cell of its own. */
next(State, Next) :-
    compound(State),
    \+ compound_name_arity(State, '$VAR', 1),
    compound_name_arguments(State, _, Next).

/* on_cycles(+Twice, +Graph, +Cuts, -Cut): Cut are the cells of Twice that lead
 * back to themselves without passing a cell that is cut. */
on_cycles([], _, _, []).
on_cycles([Number|Twice], Graph, Cuts, Cut) :-
    state(Number, Graph, State), next(State, Next), empty_assoc(Seen),
    (   leads_to(Next, Number, Graph, Cuts, Seen)
    ->  Cut = [Number|Cut1], Cuts1 = Cuts
    ;   Cut = Cut1, del_assoc(Number, Cuts, _, Cuts1)
    ),
    on_cycles(Twice, Graph, Cuts1, Cut1).

leads_to([Number|Numbers], Goal, Graph, Cuts, Seen) :-
    (   Number =:= Goal -> true
    ;   ( get_assoc(Number, Cuts, _) -> true ; get_assoc(Number, Seen, _) )
    ->  leads_to(Numbers, Goal, Graph, Cuts, Seen)
    ;   state(Number, Graph, State),
        (   next(State, Next)
        ->  put_assoc(Number, Seen, true, Seen1),
            append(Next, Numbers, Numbers1),
            leads_to(Numbers1, Goal, Graph, Cuts, Seen1)
        ;   leads_to(Numbers, Goal, Graph, Cuts, Seen)
        )
    ).

/* cell(+Number, +Graph, +Known, +Built0, -Built, -Term): the cell with names in
 * place of the cells that have one. What is met again is not built again. */
cell(Number, Graph, Known, Built0, Built, Term) :-
    state(Number, Graph, State),
    (   compound(State)
    ->  compound_name_arguments(State, Name, Numbers),
        same_length(Numbers, Arguments),
        compound_name_arguments(Term, Name, Arguments),
        cells(Numbers, Arguments, Graph, Known, Built0, Built)
    ;   Term = State, Built = Built0
    ).

cells([], [], _, _, Built, Built).
cells([Number|Numbers], [Term|Terms], Graph, Known, Built0, Built) :-
    (   get_assoc(Number, Known, Term) -> Built1 = Built0, Work = none
    ;   get_assoc(Number, Built0, Term) -> Built1 = Built0, Work = none
    ;   Work = cell
    ),
    (   Work == none -> cells(Numbers, Terms, Graph, Known, Built1, Built)
    ;   Numbers == []
    ->  Terms = [], put_assoc(Number, Built0, Term, Built2),
        cell(Number, Graph, Known, Built2, Built, Term)
    ;   put_assoc(Number, Built0, Term, Built2),
        cell(Number, Graph, Known, Built2, Built3, Term),
        cells(Numbers, Terms, Graph, Known, Built3, Built)
    ).

/* '$unqualified_goal'(+Module, +Goal, -Plain): without the modules that a
 * goal does not need in Module, also in the goals that wait for a value. */
'$unqualified_goal'(_, Goal, Plain) :- var(Goal), !, Plain = Goal.
'$unqualified_goal'(Module, From:Goal, Plain) :- !,
    (   From == Module -> within(Module, Goal, Plain)
    ;   atom(From), callable(Goal), Goal \= _:_
    ->  (   same_in(Module, From, Goal) -> within(Module, Goal, Plain)
        ;   within(From, Goal, Plain0), Plain = From:Plain0
        )
    ;   Plain = From:Goal
    ).
'$unqualified_goal'(Module, Goal, Plain) :- within(Module, Goal, Plain).

within(_, Goal, Plain) :- var(Goal), !, Plain = Goal.
within(Module, (A, B), Plain) :- !,
    Plain = (A1, B1), '$unqualified_goal'(Module, A, A1), '$unqualified_goal'(Module, B, B1).
within(Module, freeze(X, Goal), Plain) :- !,
    Plain = freeze(X, Goal1), '$unqualified_goal'(Module, Goal, Goal1).
within(Module, when(Condition, Goal), Plain) :- !,
    Plain = when(Condition, Goal1), '$unqualified_goal'(Module, Goal, Goal1).
within(_, Goal, Goal).

/* From:Goal is the same predicate as Goal in Module: one that From defines, or
 * a built-in one. What a predicate of a library does in the module that calls
 * it would be lost. */
same_in(Module, From, Goal) :-
    predicate_property(Module:Goal, implementation_module(Home)),
    module_property(Home, class(Class)),
    (   Home == From -> true
    ;   Class == system, predicate_property(From:Goal, implementation_module(Home))
    ),
    \+ ( Class \== user, predicate_property(From:Goal, transparent) ).
