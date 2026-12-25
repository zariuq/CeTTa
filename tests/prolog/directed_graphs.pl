% library(ugraphs): a graph is a sorted list of Vertex-Neighbours.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(ugraphs)).
:- discontiguous law/3.

g(1, [1-[2,3], 2-[3], 3-[], 4-[1,5], 5-[4]]).
g(2, [a-[a], b-[a], c-[]]).
g(3, [1-[2], 2-[1]]).
g(4, []).
g(5, [1-[], 2-[]]).
numbered(N, G) :- findall(I-J, ( between(1, N, I), J is I+1, J =< N ), Es), numlist(1, N, Vs), vertices_edges_to_ugraph(Vs, Es, G).

law((g(N, G), add_vertices(G, [0,3,9], X)), N-X,
    [1-[0-[],1-[2,3],2-[3],3-[],4-[1,5],5-[4],9-[]], 2-[0-[],3-[],9-[],a-[a],b-[a],c-[]],
     3-[0-[],1-[2],2-[1],3-[],9-[]], 4-[0-[],3-[],9-[]], 5-[0-[],1-[],2-[],3-[],9-[]]]).
law((g(1, G), add_vertices(G, [], X)), X, [[1-[2,3],2-[3],3-[],4-[1,5],5-[4]]]).
law(add_vertices([1-[2],2-[]], [b,a], X), X, [[1-[2],2-[],a-[],b-[]]]).
law(add_vertices(foo, [a], _), x, []).
law(add_vertices([a-[]], foo, _), x, raises(type_error(list, foo))).

law((g(1, G), member(Vs, [[2,9],[2,4,2],[],[5,1]]), del_vertices(G, Vs, X)), X,
    [[1-[3],3-[],4-[1,5],5-[4]], [1-[3],3-[],5-[]], [1-[2,3],2-[3],3-[],4-[1,5],5-[4]], [2-[3],3-[],4-[]]]).
law(del_vertices([a-[a],b-[a],c-[]], [a], X), X, [[b-[],c-[]]]).
law(del_vertices([], [a], X), X, [[]]).
law(del_vertices([Y-[],f(X)-[Y]], [Y], Z), Z, [[f(X)-[]]]).
law(del_vertices(foo, [a], _), x, []).
law(del_vertices([a-[]], foo, _), x, raises(type_error(list, foo))).

law((g(1, G), add_edges(G, [1-4,7-8,1-2], X)), X, [[1-[2,3,4],2-[3],3-[],4-[1,5],5-[4],7-[8],8-[]]]).
law(add_edges([], [1-2,2-1,1-2], X), X, [[1-[2],2-[1]]]).
law(add_edges([1-[2,9],2-[]], [1-5,1-3], X), X, [[1-[2,3,5,9],2-[],3-[],5-[]]]).
law(add_edges([a-[]], [foo], _), x, []).
law(add_edges([a-[]], foo, _), x, raises(type_error(list, foo))).

law((g(1, G), del_edges(G, [1-2,1-9,7-8], X)), X, [[1-[3],2-[3],3-[],4-[1,5],5-[4]]]).
law((g(1, G), del_edges(G, [4-5,4-1,4-5], X)), X, [[1-[2,3],2-[3],3-[],4-[],5-[4]]]).
law(del_edges([], [1-2], X), X, [[]]).
law(del_edges([a-[]], [foo], _), x, []).

law((g(N, G), transitive_closure(G, X)), N-X,
    [1-[1-[2,3],2-[3],3-[],4-[1,2,3,4,5],5-[1,2,3,4,5]], 2-[a-[a],b-[a],c-[]], 3-[1-[1,2],2-[1,2]], 4-[], 5-[1-[],2-[]]]).
law(transitive_closure([1-[2,3],2-[4,5],4-[6]], X), X, [[1-[2,3,4,5,6],2-[4,5,6],4-[6]]]).
law((numbered(300, G), transitive_closure(G, X), nth1(1, X, 1-L), length(L, N), last(X, Z)), N-Z, [299-(300-[])]).
law(transitive_closure(foo, _), x, []).

law(compose([1-[2],2-[3]], [2-[4],3-[1,2,4]], X), X, [[1-[4],2-[1,2,4],3-[]]]).
law(compose([], [1-[2]], X), X, [[1-[]]]).
law(compose([1-[2]], [], X), X, [[1-[]]]).
law(compose([a-[b,c]], [b-[x],c-[x,y],z-[w]], X), X, [[a-[x,y],b-[],c-[],z-[]]]).

law((g(N, G), complement(G, X)), N-X,
    [1-[1-[4,5],2-[1,4,5],3-[1,2,4,5],4-[2,3],5-[1,2,3]], 2-[a-[b,c],b-[c],c-[a,b]], 3-[1-[],2-[]], 4-[], 5-[1-[2],2-[1]]]).
law(complement(foo, _), x, []).

% The new vertex comes before all others.
law((connect_ugraph([1-[2],2-[]], S, X)), S-X, [0-[0-[1,2],1-[2],2-[]]]).
law((connect_ugraph([a-[],b-[],c-[a]], S, X)), S-X, [0-[0-[a,b,c],a-[],b-[],c-[a]]]).
law((member(V, [-3, 1.5, "s", f(x)]), connect_ugraph([V-[]], S, _)), S, [-4, 0.5, 0, 0]).
law(connect_ugraph([], S, X), S-X, [0-[]]).

law(ugraph_union([1-[2],2-[3]], [2-[4],3-[1,2,4]], X), X, [[1-[2],2-[3,4],3-[1,2,4]]]).
law((ugraph_union([], [2-[4]], X), ugraph_union([2-[4]], [], Y)), X-Y, [[2-[4]]-[2-[4]]]).

law(vertices([1-[2],2-[]], X), X, [[1,2]]).
law(vertices(foo, _), x, []).
law((edges([a-[b,c],b-[c],c-[]], X)), X, [[a-b,a-c,b-c]]).
law(edges([a-foo], _), x, []).
law(neighbours(1, [1-[2]], X), X, [[2]]).
law(neighbors(2, [1-[2]], _), x, []).
law(reachable(1, [1-[2],2-[3],3-[1],4-[1]], X), X, [[1,2,3]]).
law(top_sort([1-[2],2-[3],3-[]], X), X, [[1,2,3]]).
law(top_sort([1-[2],2-[3],3-[1]], _), x, []).
law(ugraph_layers([a-[c,d],b-[d],c-[],d-[]], X), X, [[[a,b],[c,d]]]).
law(transpose_ugraph([1-[2,3],2-[3],3-[]], X), X, [[1-[],2-[1],3-[1,2]]]).
law(vertices_edges_to_ugraph([a,b], [c-d,a-d], X), X, [[a-[d],b-[],c-[d],d-[]]]).
law(vertices_edges_to_ugraph([b,a], [b-a], X), X, [[a-[],b-[a]]]).
law(vertices_edges_to_ugraph([a], _, _), x, raises(instantiation_error)).

% Large ones.
law((numbered(1000, G), del_vertices(G, [500], G1), add_edges(G1, [499-501], G2), top_sort(G2, L), length(L, N)), N, [999]).
law((numbered(1000, G), ugraph_layers(G, Ls), length(Ls, N)), N, [1000]).
law((numbered(50000, G), transpose_ugraph(G, G1), transpose_ugraph(G1, G2), G == G2), x, [x]).
law((numbered(50000, G), del_vertices(G, [7], G1), add_edges(G1, [6-7,7-8], G2), G == G2), x, [x]).

:- initialization(( check_laws(directed_graphs), halt )).
