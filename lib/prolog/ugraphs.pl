:- module(ugraphs, [vertices/2, edges/2, vertices_edges_to_ugraph/3,
                    neighbors/3, neighbours/3, transpose_ugraph/2,
                    reachable/3, ugraph_layers/2, top_sort/2,
                    add_vertices/3, del_vertices/3, add_edges/3, del_edges/3,
                    ugraph_union/3, transitive_closure/2, compose/3, complement/2,
                    connect_ugraph/3]).
:- autoload(library(error)).
:- autoload(library(ordsets)).
:- autoload(library(lists), [append/2]).
:- autoload(library(pairs),
    [pairs_keys/2, pairs_values/2, pairs_keys_values/3, group_pairs_by_key/2]).
:- autoload(library(assoc)).

% A graph whose rows end in a variable ends there.
vertices([], []) :- !.
vertices([V-_|Rows], [V|Vs]) :- vertices(Rows, Vs).

% Include isolated vertices and both ends of every edge. Sorting before
% grouping retains variable identity and removes duplicate edges.
vertices_edges_to_ugraph(Vertices, Edges, Graph) :-
    sort(Edges, Ordered), pairs_keys_values(Ordered, From, To),
    append([Vertices,From,To], All), sort(All, Keys),
    group_pairs_by_key(Ordered, Groups),
    adjacency(Keys, Groups, Graph).

adjacency([], [], []).
adjacency([K|Ks], Groups, [K-Ns|Rows]) :-
    ( Groups = [X-Adj|Rest], X == K -> Ns = Adj, Tail = Rest
    ; Ns = [], Tail = Groups ),
    adjacency(Ks, Tail, Rows).

neighbors(V, [X-Ns|Rows], Neighbors) :-
    (   X == V -> Neighbors = Ns
    ;   var(Rows) -> instantiation_error(Rows)
    ;   neighbors(V, Rows, Neighbors)
    ).
neighbours(V, Graph, Ns) :- neighbors(V, Graph, Ns).

edges([], []) :- !.
edges([V-Ns|Rows], Edges) :-
    outgoing(Ns, V, Edges, Tail), edges(Rows, Tail).
outgoing([], _, Tail, Tail) :- !.
outgoing([W|Ws], V, [V-W|Rest], Tail) :- outgoing(Ws, V, Rest, Tail).

transpose_ugraph(Graph, Transposed) :-
    vertices(Graph, Vs), edges(Graph, Es), pairs_keys_values(Es, From, To),
    pairs_keys_values(Reversed, To, From), vertices_edges_to_ugraph(Vs, Reversed, Transposed).

reachable(V, Graph, Reachable) :-
    rows(Graph, Rows, _), index(Rows, Index),
    empty_assoc(Empty), visit([[V]], Index, Empty, Seen), assoc_to_keys(Seen, Reachable).

% The rows of a graph and what follows the last one.
rows(Graph, Rows, End) :-
    (   var(Graph) -> instantiation_error(Graph)
    ;   Graph = [V-Ns|Graph1] -> Rows = [V-Ns|Rows1], rows(Graph1, Rows1, End)
    ;   Rows = [], End = Graph
    ).

% The neighbours by vertex. Of two rows for one vertex the first counts.
index(Rows, Index) :-
    (   Rows = [V-_|Rest], ascending(Rest, V) -> list_to_assoc(Rows, Index)
    ;   keysort(Rows, Ordered), firsts(Ordered, Unique), list_to_assoc(Unique, Index)
    ).
ascending([], _).
ascending([W-_|Rows], V) :- V @< W, ascending(Rows, W).
firsts([], []).
firsts([V-Ns|Rows], [V-Ns|Firsts]) :- behind(Rows, V, Rest), firsts(Rest, Firsts).
behind([W-_|Rows], V, Rest) :- W == V, !, behind(Rows, V, Rest).
behind(Rows, _, Rows).

% The vertices to look at come in lists. Each has to be a vertex of the graph.
visit([], _, Seen, Seen).
visit([Vs|Rest], Index, Seen0, Seen) :-
    (   Vs == [] -> visit(Rest, Index, Seen0, Seen)
    ;   Vs = [V|Vs1],
        (   get_assoc(V, Seen0, _) -> visit([Vs1|Rest], Index, Seen0, Seen)
        ;   get_assoc(V, Index, Ns), put_assoc(V, Seen0, true, Seen1),
            visit([Ns,Vs1|Rest], Index, Seen1, Seen)
        )
    ).

top_sort(Graph, Sorted) :- ugraph_layers(Graph, Layers), append(Layers, Sorted).

% Kahn's algorithm. In each layer the last incoming edge to disappear
% determines when its target joins the next queue.
ugraph_layers(Graph, Layers) :-
    transpose_ugraph(Graph, Incoming), counts(Incoming, Counts, Ready),
    index(Counts, Degrees), index(Graph, Index),
    length(Graph, N), layers(Ready, N, Index, Degrees, Layers).

counts([], [], []).
counts([V-Ns|Rows], [V-N|Rest], Ready) :-
    length(Ns, N), ( N == 0 -> Ready = [V|Tail] ; Ready = Tail ),
    counts(Rows, Rest, Tail).

layers([], N, _, _, []) :- N == 0.
layers([V|Vs], N, Index, Degrees, [[V|Vs]|Layers]) :-
    drain([V|Vs], Index, N, Left, Degrees, After, Next),
    layers(Next, Left, Index, After, Layers).

drain([], _, N, N, Degrees, Degrees, []).
drain([V|Vs], Index, N, Left, Degrees, After, Next) :-
    get_assoc(V, Index, Ns), lower(Ns, Degrees, Updated, Next, Tail),
    M is N-1, drain(Vs, Index, M, Left, Updated, After, Tail).

lower([], Degrees, Degrees, Tail, Tail).
lower([V|Vs], Degrees, After, Next, Tail) :-
    get_assoc(V, Degrees, N), M is N-1, put_assoc(V, Degrees, M, Updated),
    ( M == 0 -> Next = [V|More] ; Next = More ),
    lower(Vs, Updated, After, More, Tail).

/* The rows of both graphs, one row for a vertex that both have. */
ugraph_union(Graph, [], Graph) :- !.
ugraph_union([], Graph, Graph) :- !.
ugraph_union([V-Ns|Rows], [W-Ms|Others], Union) :-
    compare(Order, V, W),
    united(Order, V-Ns, Rows, W-Ms, Others, Union).
united(<, Row, Rows, Other, Others, [Row|Union]) :- ugraph_union(Rows, [Other|Others], Union).
united(>, Row, Rows, Other, Others, [Other|Union]) :- ugraph_union([Row|Rows], Others, Union).
united(=, V-Ns, Rows, _-Ms, Others, [V-Both|Union]) :-
    ord_union(Ns, Ms, Both),
    ugraph_union(Rows, Others, Union).

add_vertices(Graph, Vertices, NewGraph) :-
    msort(Vertices, Ordered), with_vertices(Graph, Ordered, NewGraph).
with_vertices([], Vs, Rows) :- !, isolated(Vs, Rows).
with_vertices(Rows, [], Rows) :- !.
with_vertices([V-Ns|Rows], [W|Ws], NewRows) :-
    compare(Order, V, W), with_vertices(Order, V-Ns, Rows, W, Ws, NewRows).
with_vertices(<, Row, Rows, W, Ws, [Row|NewRows]) :- with_vertices(Rows, [W|Ws], NewRows).
with_vertices(=, Row, Rows, _, Ws, [Row|NewRows]) :- with_vertices(Rows, Ws, NewRows).
with_vertices(>, Row, Rows, W, Ws, [W-[]|NewRows]) :- with_vertices([Row|Rows], Ws, NewRows).
isolated([], []).
isolated([V|Vs], [V-[]|Rows]) :- isolated(Vs, Rows).

add_edges(Graph, Edges, NewGraph) :-
    vertices_edges_to_ugraph([], Edges, More),
    ugraph_union(Graph, More, NewGraph).

del_vertices(Graph, Vertices, NewGraph) :-
    sort(Vertices, Gone),
    ( Gone == [] -> NewGraph = Graph ; without_vertices(Graph, Gone, Gone, NewGraph) ).
without_vertices([], _, _, []).
without_vertices([V-Ns|Rows], Gone, Later, NewGraph) :-
    from(Later, V, Next),
    (   Next = [W|_], W == V -> NewGraph = NewRows
    ;   NewGraph = [V-Left|NewRows], ord_subtract(Ns, Gone, Left)
    ),
    without_vertices(Rows, Gone, Next, NewRows).

% The part of an ordered list that starts at Key or behind it.
from([X|Xs], Key, Rest) :- X @< Key, !, from(Xs, Key, Rest).
from(Xs, _, Xs).

del_edges(Graph, Edges, NewGraph) :-
    sort(Edges, Ordered), pairs_keys(Ordered, _), group_pairs_by_key(Ordered, Gone),
    without_edges(Graph, Gone, NewGraph).
without_edges(Rows, [], Rows) :- !.
without_edges([], _, []).
without_edges([V-Ns|Rows], Gone, [Row|NewRows]) :-
    row(Gone, V, Without, Next),
    ( Without == [] -> Row = V-Ns ; Row = V-Left, ord_subtract(Ns, Without, Left) ),
    without_edges(Rows, Next, NewRows).

% What the ordered rows say of V, nothing if they have no row for it, and the rows behind it.
row([W-Ns|Rows], V, Found, Rest) :-
    compare(Order, W, V),
    (   Order = (<) -> row(Rows, V, Found, Rest)
    ;   Order = (=) -> Found = Ns, Rest = Rows
    ;   Found = [], Rest = [W-Ns|Rows]
    ).
row([], _, [], []).

/* A vertex is its own neighbour in the closure if a path leads back to it. */
transitive_closure([], []) :- !.
transitive_closure(Graph, Closure) :-
    rows(Graph, Rows, []), pairs_values(Rows, Sets), must_be(list(list), Sets),
    index(Rows, Index), closed(Rows, Index, Closure0), Closure = Closure0.
closed([], _, []).
closed([V-Ns|Rows], Index, [V-All|Closure]) :-
    empty_assoc(Empty), reached(Ns, Index, Empty, Seen), assoc_to_keys(Seen, All),
    closed(Rows, Index, Closure).
reached([], _, Seen, Seen).
reached([V|Vs], Index, Seen0, Seen) :-
    (   get_assoc(V, Seen0, _) -> Seen1 = Seen0
    ;   put_assoc(V, Seen0, true, Seen2),
        ( get_assoc(V, Index, Ns) -> reached(Ns, Index, Seen2, Seen1) ; Seen1 = Seen2 )
    ),
    reached(Vs, Index, Seen1, Seen).

/* The paths of one edge of the first graph and one of the second. */
compose(First, Second, Composition) :-
    vertices(First, Vs), vertices(Second, Ws), ord_union(Vs, Ws, All),
    index(Second, Index), composed(All, First, Index, Composition).
composed([], _, _, []).
composed([V|Vs], First, Index, [V-Ends|Rows]) :-
    row(First, V, Middle, Rest), ends(Middle, Index, Sets), ord_union(Sets, Ends),
    composed(Vs, Rest, Index, Rows).
ends(Vs, Index, Sets) :-
    (   nonvar(Vs), Vs = [V|Vs1]
    ->  ( get_assoc(V, Index, Ns) -> Sets = [Ns|Rest] ; Sets = Rest ), ends(Vs1, Index, Rest)
    ;   Sets = []
    ).

% No vertex becomes a neighbour of itself.
complement(Graph, Complement) :-
    vertices(Graph, Vertices), complement(Graph, Vertices, Complement).
complement([], _, []).
complement([V-Ns|Rows], Vertices, [V-Others|Complement]) :-
    ord_add_element(Ns, V, Without), ord_subtract(Vertices, Without, Others),
    complement(Rows, Vertices, Complement).

% The new vertex stands before every other: a number below the first one, or 0,
% as all that is no number and no variable comes after the numbers.
connect_ugraph([], 0, []) :- !.
connect_ugraph(Graph, Start, [Start-Vertices|Graph]) :-
    vertices(Graph, Vertices), Vertices = [First|_],
    (   var(First) -> instantiation_error(First)
    ;   number(First) -> Start is First-1
    ;   Start = 0
    ).
