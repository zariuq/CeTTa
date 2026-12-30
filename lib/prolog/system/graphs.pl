/* Terms as graphs, and a comparison that says what its answer rests on.
 *
 * An automaton describes the cells of a term by numbers. Its argument I is
 * state I: a compound of the numbers of the states that follow, or a leaf.
 * State 1 is the term itself. The compound states come first, in the order of
 * a walk through the term from left to right, then the leaves in the order in
 * which the compound states mention them. */
:- module(system_graphs, [term_automaton/2, automaton_minimal/2, automaton_minimal/3,
                          term_minimal/2, term_factorized/3, term_factorized/4, variant_sha1/2,
                          '$factorize_term'/3,
                          partial_compare/3]).
:- autoload(library(lists)).
:- autoload(library(apply)).
:- autoload(library(sha)).
:- meta_predicate with_cycles(0).

term_automaton(Term, Automaton) :-
    (   var(Automaton)
    ->  '$term_graph'(Term, States),
        compound_name_arguments(Automaton, automaton, States)
    ;   states(Automaton, term_automaton/2, States),
        denoted(States, Term0),
        Term = Term0
    ).

automaton_minimal(Automaton, Minimal) :-
    states(Automaton, automaton_minimal/2, States),
    minimal(States, States1, _),
    compound_name_arguments(Minimal0, automaton, States1),
    Minimal = Minimal0.

automaton_minimal(Automaton, Minimal, Map) :-
    states(Automaton, automaton_minimal/3, States),
    minimal(States, States1, Numbers),
    compound_name_arguments(Minimal0, automaton, States1),
    compound_name_arguments(Map0, map, Numbers),
    Minimal-Map = Minimal0-Map0.

term_minimal(Term, Minimal) :-
    '$term_graph'(Term, States),
    minimal(States, States1, _),
    denoted(States1, Minimal0),
    Minimal = Minimal0.

/* A term with cycles is known by its minimal graph, which has one ordered list
 * of states for every unfolding, including a cycle written with extra
 * turns. Edges are positive state numbers. Negative variable numbers
 * therefore cannot be mistaken for an edge of a user compound named
 * '$variable'. */
variant_sha1(Term, Hash) :-
    ( term_attvars(Term, []) -> true ; wrong(type_error(free_of_attvar, Term), variant_sha1/2) ),
    '$term_digest'(Term, Digest), !, Hash = Digest.
variant_sha1(Term, Hash) :-
    '$term_graph'(Term, States),
    minimal(States, Ordered, _),
    copy_term_nat(Ordered, Copy),
    term_variables(Copy, Vars), length(Vars, N), Start is -N,
    numbervars(Copy, Start, 0, [functor_name('$variable')]),
    format(string(Text), "~k", [Copy]),
    sha_hash(Text, Bytes, [encoding(utf8)]),
    hash_atom(Bytes, Hash).

wrong(Error, PI) :- throw(error(Error, context(system:PI, _))).

/* The states of an automaton, when each state that they name is one of them. */
states(Automaton, PI, States) :-
    (   var(Automaton) -> wrong(instantiation_error, PI)
    ;   compound(Automaton) -> compound_name_arguments(Automaton, _, States)
    ;   wrong(type_error(compound, Automaton), PI)
    ),
    length(States, Count),
    (   Count =:= 0 -> wrong(domain_error(automaton, Automaton), PI)
    ;   maplist(state(Count, PI), States)
    ).
state(Count, PI, State) :-
    (   compound(State) -> compound_name_arguments(State, _, Next), maplist(state_of(Count, PI), Next)
    ;   true
    ).
state_of(Count, PI, State) :-
    (   integer(State) -> ( State >= 1, State =< Count -> true ; wrong(existence_error(state, State), PI) )
    ;   var(State) -> wrong(instantiation_error, PI)
    ;   wrong(type_error(integer, State), PI)
    ).

/* The term has a cell of its own for each compound state. */
denoted(States, Term) :-
    maplist(cell, States, Cells), array(Cells, Array),
    with_cycles(maplist(linked(Array), States, Cells)),
    Cells = [Term|_].
cell(State, Cell) :-
    (   compound(State) -> compound_name_arity(State, Name, Arity), compound_name_arity(Cell, Name, Arity)
    ;   Cell = State
    ).
linked(Array, State, Cell) :-
    (   compound(State)
    ->  compound_name_arguments(State, _, Next), compound_name_arguments(Cell, _, Arguments),
        maplist(element(Array), Next, Arguments)
    ;   true
    ).

/* Here a cycle is meant, whatever the flag occurs_check says. */
with_cycles(Goal) :-
    current_prolog_flag(occurs_check, Check),
    (   Check == false -> once(Goal)
    ;   setup_call_cleanup(set_prolog_flag(occurs_check, false), once(Goal),
                           set_prolog_flag(occurs_check, Check))
    ).

/* A list by the numbers of its elements, in rows because of the arity. */
array(List, Array) :- rows(List, Rows), compound_name_arguments(Array, array, Rows).
rows([], []) :- !.
rows(List, [Row|Rows]) :- row(1024, List, Items, Rest), compound_name_arguments(Row, row, Items), rows(Rest, Rows).
row(_, [], Items, Rest) :- !, Items = [], Rest = [].
row(0, List, Items, Rest) :- !, Items = [], Rest = List.
row(N, [X|Xs], [X|Ys], Rest) :- N1 is N-1, row(N1, Xs, Ys, Rest).

element(Array, I, X) :-
    R is ((I-1)>>10) + 1, arg(R, Array, Row),
    C is ((I-1) /\ 1023) + 1, arg(C, Row, X).

/* minimal(+States, -Minimal, -Numbers): the least states with the same
 * meaning, and for each of States the number of the one that is the same, 0 if
 * the first state leads to none. States from which no cycle can be reached get
 * their classes from the leaves upwards, the others by the refinement of a
 * partition. */
minimal(States, Minimal, Numbers) :-
    array(States, Array),
    same_length(States, Nodes), array(Nodes, NodeArray),
    length(States, Size), visit_from(1, Size, Array, NodeArray, Found),
    partition(tree, Found, Trees, Others),
    keysort(Trees, Ordered),
    levels(Ordered, NodeArray, 0, Count, Classes, Classes1),
    cyclic_classes(Others, NodeArray, Count, Classes1),
    array(Classes, ClassArray),
    Nodes = [node(_, First, _, _)|_],
    ordered(First, ClassArray, Minimal),
    maplist(number_of(ClassArray), Nodes, Numbers).

number_of(Classes, node(_, Class, _, _), Number) :-
    element(Classes, Class, class(_, Number0)),
    (   var(Number0) -> Number = 0 ; Number = Number0   ).

/* node(State, Class, Height, Place): Height is the length of the longest way
 * to a leaf, or `cyclic`. It is unbound as long as the way that is walked
 * passes through the node. */
visit_from(I, Size, States, Nodes, Found) :-
    (   I > Size -> Found = []
    ;   visit(I, States, Nodes, _, Found, Found1), I1 is I+1, visit_from(I1, Size, States, Nodes, Found1)
    ).
visit(I, States, Nodes, Height, Found0, Found) :-
    element(Nodes, I, Node),
    (   nonvar(Node) -> Node = node(_, _, Height0, _), Found = Found0, seen(Height0, Height)
    ;   element(States, I, State),
        Node = node(State, _, Height, _),
        Found0 = [Height-Node|Found1],
        (   compound(State)
        ->  compound_name_arguments(State, _, Next), visit_all(Next, States, Nodes, 0, Height1, Found1, Found),
            Height = Height1
        ;   Height = 0, Found = Found1
        )
    ).
seen(Height0, Height) :- ( var(Height0) -> Height = cyclic ; Height = Height0 ).

visit_all([], _, _, Height, Height, Found, Found).
visit_all([I|Is], States, Nodes, Height0, Height, Found0, Found) :-
    visit(I, States, Nodes, Height1, Found0, Found1),
    higher(Height0, Height1, Height2),
    visit_all(Is, States, Nodes, Height2, Height, Found1, Found).
higher(Height0, Height1, Height) :-
    (   ( Height0 == cyclic ; Height1 == cyclic ) -> Height = cyclic
    ;   Height is max(Height0, Height1+1)
    ).
tree(Height-_) :- integer(Height).

/* What a state looks like in terms of classes. */
look(Nodes, node(State, _, _, _), Look) :-
    (   compound(State)
    ->  compound_name_arguments(State, Name, Next), maplist(class_of(Nodes), Next, Classes),
        compound_name_arguments(Look, Name, Classes)
    ;   Look = State
    ).
class_of(Nodes, I, Class) :- element(Nodes, I, node(_, Class, _, _)).

levels([], _, Count, Count, Classes, Classes).
levels([Height-Node|Nodes0], Nodes, Count0, Count, Classes0, Classes) :-
    level(Nodes0, Height, Same, Others),
    maplist(looks(Nodes), [Node|Same], Looks),
    keysort(Looks, Sorted),
    numbered(Sorted, Count0, Count1, Classes0, Classes1),
    levels(Others, Nodes, Count1, Count, Classes1, Classes).
level(Nodes, Height, Same, Others) :-
    (   Nodes = [Height-Node|Nodes1] -> Same = [Node|Same1], level(Nodes1, Height, Same1, Others)
    ;   Same = [], Others = Nodes
    ).
looks(Nodes, Node, Look-Class) :- Node = node(_, Class, _, _), look(Nodes, Node, Look).

/* Equal looks are next to each other. */
numbered([], Count, Count, Classes, Classes).
numbered([Look-Class|Looks], Count0, Count, [class(Look,_)|Classes0], Classes) :-
    Class is Count0+1, same_look(Looks, Look, Class, Others),
    numbered(Others, Class, Count, Classes0, Classes).
same_look(Looks, Look, Class, Others) :-
    (   Looks = [Look1-Class1|Looks1], Look1 == Look -> Class1 = Class, same_look(Looks1, Look, Class, Others)
    ;   Others = Looks
    ).

/* The nodes that lead to a cycle. They are first told apart by what they show
 * themselves. Then a block of nodes that look alike is split when the nodes
 * that follow turn out to be in different blocks. The largest part keeps the
 * number of the block, so a node moves to another block at most log N times,
 * and only the nodes before one that moved are looked at again. */
cyclic_classes([], _, _, []) :- !.
cyclic_classes(Found, Nodes, Count, Classes) :-
    placed(Found, 0, Size),
    maplist(cyclic_look(Nodes), Found, Looks, Nexts),
    keysort(Looks, Sorted), parts(Sorted, Parts),
    ways(Nexts, 1, Ways, []), sort(Ways, Ways1), before(1, Size, Ways1, Befores),
    maplist(new_cell, Nexts, Befores, CellList), array(CellList, Cells),
    length(Blocks0, Size), maplist(new_block, Blocks0), array(Blocks0, Blocks),
    first_blocks(Parts, Cells, Blocks, 0, Last0),
    numlist(1, Last0, Work),
    refine(Work, Cells, Blocks, Last0, _),
    maplist(cyclic_class(Cells, Count), Found, Pairs),
    keysort(Pairs, Pairs1), representatives(Pairs1, 0, Nodes, Classes).

placed([], Size, Size).
placed([_-node(_, _, _, Place)|Nodes], Size0, Size) :- Place is Size0+1, placed(Nodes, Place, Size).

cyclic_look(Nodes, _-node(State, _, _, Place), Look-Place, Places) :-
    compound_name_arguments(State, Name, Next),
    shown(Next, Nodes, Shown, Places),
    compound_name_arguments(Look, Name, Shown).
shown([], _, [], []).
shown([I|Is], Nodes, [X|Xs], Places) :-
    element(Nodes, I, node(_, Class, Height, Place)),
    (   Height == cyclic -> X = (-), Places = [Place|Places1] ; X = Class, Places = Places1   ),
    shown(Is, Nodes, Xs, Places1).

ways([], _, Ways, Ways).
ways([Next|Nexts], Place, Ways0, Ways) :-
    ways_from(Next, Place, Ways0, Ways1), Place1 is Place+1, ways(Nexts, Place1, Ways1, Ways).
ways_from([], _, Ways, Ways).
ways_from([To|Tos], Place, [To-Place|Ways0], Ways) :- ways_from(Tos, Place, Ways0, Ways).

before(Place, Size, Ways, Befores) :-
    (   Place > Size -> Befores = []
    ;   Befores = [Before|Befores1], before_place(Ways, Place, Before, Ways1),
        Place1 is Place+1, before(Place1, Size, Ways1, Befores1)
    ).
before_place(Ways, Place, Before, Others) :-
    (   Ways = [Place-From|Ways1] -> Before = [From|Before1], before_place(Ways1, Place, Before1, Others)
    ;   Before = [], Others = Ways
    ).

/* '$cell'(Next, Before, Block, Marked), '$block'(Size, Members, MarkedMembers) */
new_cell(Next, Before, '$cell'(Next, Before, 0, true)).
new_block('$block'(0, [], [])).

/* part(Size, Look, Members, Others): Others is true if the unmarked members
 * of the block belong to the part as well. */
parts([], []).
parts([Look-Place|Pairs], [part(Size,Look,[Place|Places],false)|Parts]) :-
    part(Pairs, Look, 1, Size, Places, Others), parts(Others, Parts).
part(Pairs, Look, Size0, Size, Places, Others) :-
    (   Pairs = [Look1-Place|Pairs1], Look1 == Look
    ->  Places = [Place|Places1], Size1 is Size0+1, part(Pairs1, Look, Size1, Size, Places1, Others)
    ;   Places = [], Size = Size0, Others = Pairs
    ).

first_blocks([], _, _, Last, Last).
first_blocks([part(Size,_,Places,_)|Parts], Cells, Blocks, Last0, Last) :-
    Last1 is Last0+1, fill(Last1, Size, Places, Cells, Blocks),
    element(Blocks, Last1, Block), Block = '$block'(_, _, _), setarg(3, Block, Places),
    first_blocks(Parts, Cells, Blocks, Last1, Last).

fill(B, Size, Places, Cells, Blocks) :-
    element(Blocks, B, Block), Block = '$block'(_, _, _),
    setarg(1, Block, Size), setarg(2, Block, Places),
    maplist(move(Cells, B), Places).
move(Cells, B, Place) :- element(Cells, Place, Cell), Cell = '$cell'(_, _, _, _), setarg(3, Cell, B).
unmark(Cells, Place) :- element(Cells, Place, Cell), Cell = '$cell'(_, _, _, _), setarg(4, Cell, false).

refine([], _, _, Last, Last).
refine([B|Work0], Cells, Blocks, Last0, Last) :-
    element(Blocks, B, Block), Block = '$block'(Size, Members0, Marked),
    setarg(3, Block, []),
    maplist(next_blocks(Cells), Marked, Looks), keysort(Looks, Sorted), parts(Sorted, Parts0),
    length(Marked, Count), Others is Size-Count,
    (   Others =:= 0 -> Members = Members0, Parts1 = Parts0
    ;   unmarked(Members0, B, Cells, Members, Place), next_blocks(Cells, Place, Look-_),
        with_others(Parts0, Look, Others, Parts1)
    ),
    largest(Parts1, part(Size1,_,Places,Rest), Parts2),
    (   Rest == true -> setarg(2, Block, Members), Parts = Parts2
    ;   setarg(2, Block, Places), maplist(complete(Members, B, Cells), Parts2, Parts)
    ),
    setarg(1, Block, Size1),
    maplist(unmark(Cells), Marked),
    new_blocks(Parts, Cells, Blocks, Last0, Last1),
    marked_before(Parts, Cells, Blocks, Work0, Work),
    refine(Work, Cells, Blocks, Last1, Last).

next_blocks(Cells, Place, Look-Place) :-
    element(Cells, Place, '$cell'(Next, _, _, _)), maplist(block_of(Cells), Next, Look).
block_of(Cells, Place, B) :- element(Cells, Place, '$cell'(_, _, B, _)).

/* The members that have left the block are dropped on the way. */
unmarked([Place|Places], B, Cells, Members, Found) :-
    element(Cells, Place, '$cell'(_, _, B1, Marked)),
    (   B1 =\= B -> unmarked(Places, B, Cells, Members, Found)
    ;   Marked == true -> Members = [Place|Members1], unmarked(Places, B, Cells, Members1, Found)
    ;   Members = [Place|Places], Found = Place
    ).

with_others([], Look, Others, [part(Others,Look,[],true)]).
with_others([part(Size,Look1,Places,Rest)|Parts0], Look, Others, Parts) :-
    (   Look1 == Look -> Size1 is Size+Others, Parts = [part(Size1,Look,Places,true)|Parts0]
    ;   Parts = [part(Size,Look1,Places,Rest)|Parts1], with_others(Parts0, Look, Others, Parts1)
    ).

largest([Part|Parts], Largest, Others) :- largest(Parts, Part, Largest, Others).
largest([], Part, Part, []).
largest([Part|Parts], Part0, Largest, [Other|Others]) :-
    arg(1, Part, Size), arg(1, Part0, Size0),
    (   Size > Size0 -> Part1 = Part, Other = Part0 ; Part1 = Part0, Other = Part   ),
    largest(Parts, Part1, Largest, Others).

complete(Members, B, Cells, part(Size,Look,Places0,Rest), part(Size,Look,Places,false)) :-
    (   Rest == true -> include(still(Cells, B), Members, Unmarked), append(Places0, Unmarked, Places)
    ;   Places = Places0
    ).
still(Cells, B, Place) :-
    element(Cells, Place, '$cell'(_, _, B1, Marked)), B1 =:= B, Marked == false.

new_blocks([], _, _, Last, Last).
new_blocks([part(Size,_,Places,_)|Parts], Cells, Blocks, Last0, Last) :-
    Last1 is Last0+1, fill(Last1, Size, Places, Cells, Blocks),
    new_blocks(Parts, Cells, Blocks, Last1, Last).

marked_before([], _, _, Work, Work).
marked_before([part(_,_,Places,_)|Parts], Cells, Blocks, Work0, Work) :-
    foldl(mark_before(Cells, Blocks), Places, Work0, Work1),
    marked_before(Parts, Cells, Blocks, Work1, Work).
mark_before(Cells, Blocks, Place, Work0, Work) :-
    element(Cells, Place, '$cell'(_, Before, _, _)),
    foldl(mark(Cells, Blocks), Before, Work0, Work).
mark(Cells, Blocks, Place, Work0, Work) :-
    element(Cells, Place, Cell), Cell = '$cell'(_, _, B, Marked),
    (   Marked == true -> Work = Work0
    ;   setarg(4, Cell, true),
        element(Blocks, B, Block), Block = '$block'(_, _, Places),
        setarg(3, Block, [Place|Places]),
        (   Places == [] -> Work = [B|Work0] ; Work = Work0   )
    ).

cyclic_class(Cells, Count, _-Node, B-Node) :-
    Node = node(_, Class, _, Place), block_of(Cells, Place, B), Class is Count+B.
representatives([], _, _, []).
representatives([B-Node|Pairs], Last, Nodes, Classes) :-
    (   B =:= Last -> Classes = Classes1
    ;   look(Nodes, Node, Look), Classes = [class(Look,_)|Classes1]
    ),
    representatives(Pairs, B, Nodes, Classes1).

/* The classes that First leads to, as the states of an automaton. */
ordered(First, Classes, States) :-
    compounds([First], Classes, 1, Next, Looks),
    (   Looks == [] -> element(Classes, First, class(Leaf, 1)), States = [Leaf]
    ;   states_of(Looks, Classes, Next, States, Leaves, Leaves)
    ).
compounds([], _, Next, Next, []).
compounds([C|Cs], Classes, Next0, Next, Looks) :-
    element(Classes, C, class(Look, Number)),
    (   compound(Look), var(Number)
    ->  Number = Next0, Next1 is Next0+1, Looks = [Look|Looks1],
        compound_name_arguments(Look, _, Following), append(Following, Cs, Cs1),
        compounds(Cs1, Classes, Next1, Next, Looks1)
    ;   compounds(Cs, Classes, Next0, Next, Looks)
    ).
states_of([], _, _, Leaves, Leaves, []).
states_of([Look|Looks], Classes, Next0, [State|States], Leaves, Leaves0) :-
    compound_name_arguments(Look, Name, Following),
    numbers(Following, Classes, Next0, Next, Numbers, Leaves0, Leaves1),
    compound_name_arguments(State, Name, Numbers),
    states_of(Looks, Classes, Next, States, Leaves, Leaves1).
numbers([], _, Next, Next, [], Leaves, Leaves).
numbers([C|Cs], Classes, Next0, Next, [Number|Numbers], Leaves0, Leaves) :-
    element(Classes, C, class(Look, Number)),
    (   var(Number) -> Number = Next0, Next1 is Next0+1, Leaves0 = [Look|Leaves1]
    ;   Next1 = Next0, Leaves1 = Leaves0
    ),
    numbers(Cs, Classes, Next1, Next, Numbers, Leaves1, Leaves).

/* A term without repeated parts, and what they are. */
term_factorized(Term, Skeleton, Substitution) :-
    factorized(Term, true, true, Skeleton, Substitution).
term_factorized(Term, Skeleton, Substitution, Options) :-
    '$option_values'(Options, [minimal-bool, dollar_var-bool], [Minimal0,Variables0], term_factorized/4),
    default(Minimal0, true, Minimal), default(Variables0, true, Variables),
    factorized(Term, Minimal, Variables, Skeleton, Substitution).

% Only what is one and the same part of Term, not what is equal.
'$factorize_term'(Term, Skeleton, Substitution) :-
    factorized(Term, false, false, Skeleton, Substitution).

default(Given, Default, Value) :- ( var(Given) -> Value = Default ; Value = Given ).

factorized(Term, Minimal, Variables, Skeleton, Substitution) :-
    (   compound(Term)
    ->  '$term_graph'(Term, States0),
        (   Minimal == true -> minimal(States0, States, _) ; States = States0   ),
        array(States, Array), same_length(States, Unseen), array(Unseen, Parts),
        factors([part(1,Term,Skeleton0)], Variables, Array, Parts, Found),
        equations(Found, Equations)
    ;   Skeleton0 = Term, Equations = []
    ),
    Skeleton-Substitution = Skeleton0-Equations.

/* part(State, Term, Image) is still to be done. A state keeps the image of the
 * term that it stands for, what this image is, and whether it is met again. */
factors([], _, _, _, []).
factors([part(I,Term,Image)|Todo0], Variables, States, Parts, Found) :-
    (   \+ compound(Term) -> Image = Term, Todo = Todo0, Found = Found1
    ;   Variables == true, Term = '$VAR'(_) -> Image = Term, Todo = Todo0, Found = Found1
    ;   element(Parts, I, Part),
        (   nonvar(Part) -> Part = seen(Image, _, again), Todo = Todo0, Found = Found1
        ;   element(States, I, State),
            Part = seen(Image, Value, _), Found = [Part|Found1],
            compound_name_arguments(State, Name, Next), compound_name_arguments(Term, _, Terms),
            following(Next, Terms, Images, Todo, Todo0),
            compound_name_arguments(Value, Name, Images)
        )
    ),
    factors(Todo, Variables, States, Parts, Found1).
following([], [], [], Todo, Todo).
following([I|Is], [T|Ts], [X|Xs], [part(I,T,X)|Todo0], Todo) :- following(Is, Ts, Xs, Todo0, Todo).

equations([], []).
equations([seen(Image,Value,Again)|Found], Equations) :-
    (   var(Again) -> Image = Value, Equations = Equations1 ; Equations = [Image=Value|Equations1]   ),
    equations(Found, Equations1).

/* partial_compare(?Order, +X, +Y): the standard order as far as no variable
 * has a say in it. Otherwise Order gives the first two parts that decide. */
partial_compare(Order, X, Y) :-
    (   ( var(Order) ; memberchk(Order, [<,=,>]) ; Order = undecided(_,_) ; Order = incomparable(_,_) ) -> true
    ;   wrong(domain_error(partial_order, Order), partial_compare/3)
    ),
    (   X == Y -> Order0 = (=)
    ;   ( var(X) ; var(Y) ) -> Order0 = undecided(X,Y)
    ;   cyclic_term(X), cyclic_term(Y) -> round(X, Y, Order0)
    ;   met(X, Y, Order0)
    ),
    Order = Order0.

met(X, Y, Order) :-
    (   same_shape(X, Y, Arity) -> parts_met(0, Arity, X, Y, [], 1000, 1000, Order)
    ;   decided(X, Y, Order)
    ).
same_shape(X, Y, Arity) :-
    compound(X), compound(Y), compound_name_arity(X, Name, Arity), compound_name_arity(Y, Name, Arity).
decided(X, Y, Order) :-
    (   ( var(X) ; var(Y) ) -> Order = undecided(X,Y)
    ;   compound(X), compound(Y)
    ->  compound_name_arity(X, F, N), compound_name_arity(Y, G, M), compare(Order, N-F, M-G)
    ;   compare(Order, X, Y)
    ).

/* A walk through both terms, of which at(I, Arity, X, Y) says that it is in
 * argument I of X and Y, those before it being equal. In terms that share parts
 * it can come past the same parts very often. So after some steps it is seen
 * whether it is in a part that is equal and can be left. */
parts_met(I0, Arity, X, Y, Above, Steps, Limit, Order) :-
    (   I0 =:= Arity -> up(Above, Steps, Limit, Order)
    ;   I is I0+1, arg(I, X, A), arg(I, Y, B),
        (   same_shape(A, B, Arity1)
        ->  (   I =:= Arity -> Above1 = Above ; Above1 = [at(I,Arity,X,Y)|Above]   ),
            (   Steps > 0 -> Steps1 is Steps-1, parts_met(0, Arity1, A, B, Above1, Steps1, Limit, Order)
            ;   equal_above(Above1, Equal) -> up(Equal, Limit, Limit, Order)
            ;   Limit1 is 2*Limit, parts_met(0, Arity1, A, B, Above1, Limit1, Limit1, Order)
            )
        ;   A == B -> parts_met(I, Arity, X, Y, Above, Steps, Limit, Order)
        ;   decided(A, B, Order)
        )
    ).
up([], _, _, =).
up([at(I,Arity,X,Y)|Above], Steps, Limit, Order) :- parts_met(I, Arity, X, Y, Above, Steps, Limit, Order).

/* What is part of equal terms is equal, so the first of the places on the way
 * down at which the terms are equal is found by halving. */
equal_above(Above, Equal) :-
    Above = [_|_], array(Above, Array), length(Above, Count), equal_at(1, Array),
    first_equal(1, Count, Array, I), Skip is I-1, length(Before, Skip), append(Before, Equal, Above).
equal_at(I, Array) :- element(Array, I, at(J,_,X,Y)), arg(J, X, A), arg(J, Y, B), A == B.
first_equal(Low, High, Array, I) :-
    (   High =:= Low -> I = Low
    ;   Middle is (Low+High+1)//2,
        (   equal_at(Middle, Array) -> first_equal(Middle, High, Array, I)
        ;   Middle1 is Middle-1, first_equal(Low, Middle1, Array, I)
        )
    ).

/* Two different terms with cycles. The first arguments that differ decide, and
 * of those the first that differ, unless this comes back to parts that it has
 * passed. To notice that, a pair of parts is kept, after 2 more steps another
 * one, then after 4, 8, ... steps. */
round(X, Y, Order) :- round(X-Y, X-Y, 0, 2, Order).
round(Pair, Kept, Steps0, Limit, Order) :-
    first_difference(Pair, Next),
    (   Next = order(Order) -> true
    ;   Steps is Steps0+1,
        (   same_pair(Next, Kept) -> Next = A-B, Order = incomparable(A,B)
        ;   Steps =:= Limit -> Limit1 is 2*Limit, round(Next, Next, 0, Limit1, Order)
        ;   round(Next, Kept, Steps, Limit, Order)
        )
    ).
first_difference(X-Y, Next) :-
    (   same_shape(X, Y, Arity) -> first_difference(1, Arity, X, Y, Next)
    ;   decided(X, Y, Order), Next = order(Order)
    ).
first_difference(I, Arity, X, Y, Next) :-
    arg(I, X, A), arg(I, Y, B),
    (   I < Arity, A == B -> I1 is I+1, first_difference(I1, Arity, X, Y, Next)
    ;   Next = A-B
    ).
same_pair(A-B, C-D) :- same_term(A, C), same_term(B, D).
