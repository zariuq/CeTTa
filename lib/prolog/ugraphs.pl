:- module(ugraphs, [vertices/2, edges/2, vertices_edges_to_ugraph/3,
                    neighbors/3, neighbours/3, transpose_ugraph/2,
                    reachable/3, ugraph_layers/2, top_sort/2]).
:- use_module(library(lists), [append/2, append/3]).
:- use_module(library(pairs), [pairs_keys/2, pairs_keys_values/3, group_pairs_by_key/2]).
:- use_module(library(assoc)).

vertices(Graph, Vertices) :- pairs_keys(Graph, Vertices).

% Include isolated vertices and both ends of every edge. Sorting before
% grouping retains variable identity and removes duplicate edges.
vertices_edges_to_ugraph(Vertices, Edges, Graph) :-
    pairs_keys_values(Edges, From, To),
    append([Vertices,From,To], All), sort(All, Keys),
    sort(Edges, Ordered), group_pairs_by_key(Ordered, Groups),
    adjacency(Keys, Groups, Graph).

adjacency([], [], []).
adjacency([K|Ks], Groups, [K-Ns|Rows]) :-
    ( Groups = [X-Adj|Rest], X == K -> Ns = Adj, Tail = Rest
    ; Ns = [], Tail = Groups ),
    adjacency(Ks, Tail, Rows).

neighbors(V, [X-Ns|Rows], Neighbors) :-
    ( X == V -> Neighbors = Ns ; X @< V, neighbors(V, Rows, Neighbors) ).
neighbours(V, Graph, Ns) :- neighbors(V, Graph, Ns).

edges([], []).
edges([V-Ns|Rows], Edges) :-
    outgoing(Ns, V, Edges, Tail), edges(Rows, Tail).
outgoing([], _, Tail, Tail).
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
