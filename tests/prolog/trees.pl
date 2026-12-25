% Red-black trees by the order of their keys.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(rbtrees)).
:- use_module(library(nb_rbtrees)).
:- discontiguous law/3.

tree(T) :- list_to_rbtree([d-4, a-1, c-3, e-5, b-2], T).
large(T) :- findall(I-Q, ( between(1, 20000, I), Q is I*I ), L), list_to_rbtree(L, T).

% The pairs from one key to another; the bounds need not be keys.
law((tree(T), rb_visit_range(T, b, d, L)), L, [[b-2,c-3,d-4]]).
law((tree(T), member(A-B, [a-a, a-z, 'A'-a, z-a, bb-d, d-c, z-zz]), rb_visit_range(T, A, B, L)), L,
    [[a-1], [a-1,b-2,c-3,d-4,e-5], [a-1], [], [c-3,d-4], [], []]).
law((tree(T), rb_visit_range(T, _, c, L)), L, [[a-1,b-2,c-3]]).
law((large(T), rb_visit_range(T, 100.5, 103, L)), L, [[101-10201,102-10404,103-10609]]).
law((large(T), forall(between(1, 5000, I), ( J is I+1, rb_visit_range(T, I, J, [I-_,J-_]) ))), x, [x]).
law((large(T), rb_visit_range(T, 1, 20000, L), length(L, N)), N, [20000]).
law((tree(T), rb_visit_range(T, a, b, [X|Y])), X-Y, [(a-1)-[b-2]]).
law((rb_new(T), rb_visit_range(T, a, b, L)), L, [[]]).

% Changed in place: what is put in stays, also when the program backtracks.
grown(Pairs, T) :- rb_new(T), forall(member(K-V, Pairs), nb_rb_insert(T, K, V)).
law((grown([b-1, a-2, c-3], T), rb_visit(T, L)), L, [[a-2,b-1,c-3]]).
law((numlist(1, 3000, Is), findall(J-I, ( member(I, Is), J is (I*7919) mod 3001 ), Ps), grown(Ps, T), is_rbtree(T), rb_visit(T, L), msort(Ps, L)), x, [x]).
law((numlist(1, 3000, Is), findall(I-I, member(I, Is), Ps), grown(Ps, T), is_rbtree(T), rb_visit(T, Ps)), x, [x]).
law((rb_new(T), findall(I-I, ( between(1, 3000, I0), I is -I0 ), Ps), forall(member(K-V, Ps), nb_rb_insert(T, K, V)), is_rbtree(T), rb_size(T, N)), N, [3000]).
law((grown([k-f(_)], T), rb_lookup(k, f(X), T), X = 1, rb_visit(T, L)), L, [[k-f(1)]]).
law((X = f(Y), rb_new(T), nb_rb_insert(T, k, X), Y = 1, rb_visit(T, L)), L, [[k-f(_)]]).
law((tree(T), nb_rb_insert(T, bb, 9), rb_visit(T, L), is_rbtree(T)), L, [[a-1,b-2,bb-9,c-3,d-4,e-5]]).
law((grown([a-1, a-2, b-3], T), rb_visit(T, L), ( is_rbtree(T) -> R = tree ; R = twice )), L-R, [[a-1,a-2,b-3]-twice]).
law((grown([b-1, a-2, c-3], T), member(K, [a, b, d]), nb_rb_get_node(T, K, N), nb_rb_node_value(N, V)), K-V, [a-2, b-1]).
law((grown([b-1, a-2], T), nb_rb_get_node(T, a, N), ( nb_rb_set_node_value(N, new), fail ; true ), rb_visit(T, L)), L, [[a-new,b-1]]).
law((rb_new(T), nb_rb_get_node(T, a, _)), x, []).

% A key can have several entries: the older ones come first.
law((grown([b-1, a-2, c-3, b-4, b-5, a-6], T), rb_visit(T, L), nb_rb_get_node(T, b, N), nb_rb_node_value(N, V)), L-V, [[a-2,a-6,b-1,b-4,b-5,c-3]-1]).
law(nb_rb_get_node(_, a, _), x, raises(instantiation_error)).
law(nb_rb_insert(foo, a, 1), x, []).

:- initialization(( check_laws(trees), halt )).
