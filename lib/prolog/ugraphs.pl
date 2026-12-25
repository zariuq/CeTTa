:- module(ugraphs, [vertices/2, edges/2, vertices_edges_to_ugraph/3,
                    neighbors/3, neighbours/3, transpose_ugraph/2,
                    reachable/3, ugraph_layers/2, top_sort/2,
                    add_vertices/3, del_vertices/3, add_edges/3, del_edges/3,
                    ugraph_union/3, transitive_closure/2, compose/3, complement/2,
                    connect_ugraph/3]).
:- autoload(library(error)).
:- autoload(library(ordsets)).
:- autoload(library(lists), [append/2, append/3]).
:- autoload(library(pairs), [pairs_keys/2, pairs_keys_values/3, group_pairs_by_key/2]).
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
    ( X == V -> Neighbors = Ns ; X @< V, neighbors(V, Rows, Neighbors) ).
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
    list_to_assoc(Graph, Index), empty_assoc(Empty),
    visit([V], Index, Empty, Seen), assoc_to_list(Seen, Pairs),
    pairs_keys(Pairs, Reachable).

visit([], _, Seen, Seen).
visit([V|Rest], Index, Visited, Seen) :-
    ( get_assoc(V, Visited, _) -> visit(Rest, Index, Visited, Seen)
    ; get_assoc(V, Index, Ns), put_assoc(V, Visited, true, More),
      append(Ns, Rest, Todo), visit(Todo, Index, More, Seen) ).

top_sort(Graph, Sorted) :- ugraph_layers(Graph, Layers), append(Layers, Sorted).

% Kahn's algorithm. In each layer the last incoming edge to disappear
% determines when its target joins the next queue.
ugraph_layers(Graph, Layers) :-
    transpose_ugraph(Graph, Incoming), counts(Incoming, Counts, Ready),
    list_to_assoc(Counts, Degrees), list_to_assoc(Graph, Index),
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
    msort(Vertices, Ordered), isolated(Ordered, Rows),
    ugraph_union(Graph, Rows, NewGraph).
isolated([], []).
isolated([V|Vs], [V-[]|Rows]) :- isolated(Vs, Rows).

add_edges(Graph, Edges, NewGraph) :-
    vertices_edges_to_ugraph([], Edges, More),
    ugraph_union(Graph, More, NewGraph).

del_vertices(Graph, Vertices, NewGraph) :-
    sort(Vertices, Gone),
    ( Gone == [] -> NewGraph = Graph ; without_vertices(Graph, Gone, Gone, NewGraph) ).
without_vertices([], _, _, []) :- !.
without_vertices([V-Ns|Rows], Gone, Later, NewGraph) :-
    from(Later, V, Next),
    (   Next = [W|_], W == V -> NewGraph = NewRows
    ;   ord_subtract(Ns, Gone, Left), NewGraph = [V-Left|NewRows]
    ),
    without_vertices(Rows, Gone, Next, NewRows).

% The part of an ordered list that starts at Key or behind it.
from([X|Xs], Key, Rest) :- X @< Key, !, from(Xs, Key, Rest).
from(Xs, _, Xs).

del_edges(Graph, Edges, NewGraph) :-
    sort(Edges, Ordered), pairs_keys(Ordered, _), group_pairs_by_key(Ordered, Gone),
    without_edges(Graph, Gone, NewGraph).
without_edges(Rows, [], Rows) :- !.
without_edges([], _, []) :- !.
without_edges([V-Ns|Rows], Gone, [V-Left|NewRows]) :-
    row(Gone, V, Without, Next), ord_subtract(Ns, Without, Left),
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
transitive_closure(Graph, Closure) :-
    vertices(Graph, _), list_to_assoc(Graph, Index),
    closed(Graph, Index, Closure).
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
    list_to_assoc(Second, Index), composed(All, First, Index, Composition).
composed([], _, _, []).
composed([V|Vs], First, Index, [V-Ends|Rows]) :-
    row(First, V, Middle, Rest), ends(Middle, Index, Sets), ord_union(Sets, Ends),
    composed(Vs, Rest, Index, Rows).
ends([], _, []).
ends([V|Vs], Index, Sets) :-
    ( get_assoc(V, Index, Ns) -> Sets = [Ns|Rest] ; Sets = Rest ),
    ends(Vs, Index, Rest).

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
    Graph = [First-_|_], vertices(Graph, Vertices),
    (   var(First) -> instantiation_error(First)
    ;   number(First) -> Start is First-1
    ;   Start = 0
    ).
