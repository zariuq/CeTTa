% Signals to an enclosing goal, hash tables, random choices, and what
% arithmetic knows about its functions.
:- use_module(laws).
:- use_module(library(intercept)).
:- use_module(library(hashtable)).
:- use_module(library(random)).
:- use_module(library(rbtrees)).
:- use_module(library(heaps)).
:- use_module(library(sha)).
:- discontiguous law/3.

law(intercept(send_signal(x), x, true), x, [x]).
law(intercept(send_signal(f(X)), f(Y), Y = 1), X-Y, [1-_]).
law(intercept((send_signal(a), send_signal(b)), X, (nb_setval(seen, X))), x, [x]).
law(intercept(send_signal(x), y, true), x, raises(unintercepted_signal(x))).
law(send_signal(x), x, raises(unintercepted_signal(x))).
law(send_silent_signal(x), x, [x]).
law(intercept(send_signal(x), x, fail), x, []).
law(intercept(intercept(send_signal(in(X)), in(Y), Y = 1), in(Z), Z = 2), X, [1]).
law(intercept(intercept(send_signal(out(X)), in(Y), Y = 1), out(Z), Z = 2), X, [2]).
law(intercept((member(X, [1, 2]), send_signal(s(X))), s(_), true), X, [1, 2]).
law((intercept(true, x, true), send_signal(x)), x, raises(unintercepted_signal(x))).
law((intercept(member(X, [1, 2]), x, true), catch(send_signal(x), error(E, _), true)), X-E,
    [1-unintercepted_signal(x), 2-unintercepted_signal(x)]).
law(intercept_all(X, (member(X0, [1, 2, 3]), send_signal(X0), fail ; true), X, Xs), Xs, [[]]).
law((nb_intercept_all(X, (send_signal(1), send_signal(2)), X, Xs)), Xs, [[1, 2]]).
law(intercept(send_signal(x), Y, (Y == x)), x, [x]).

fill(0, _) :- !.
fill(N, H) :- ht_put(H, N, N), N1 is N-1, fill(N1, H).
law((ht_new(H), ht_put(H, a, 1), ht_put(H, b, 2), ht_put(H, a, 3), ht_get(H, a, X), ht_size(H, N)), X-N,
    [3-2]).
law((ht_new(H), ht_get(H, a, _)), x, []).
law((ht_pairs(H, [a-1, b-2]), ht_keys(H, K0), msort(K0, K), ht_values(H, V0), msort(V0, V)), K-V,
    raises(existence_error(procedure, ht_values/2))).
law((ht_pairs(H, [a-1, b-2]), ht_del(H, a, V), ht_pairs(H, P)), V-P, [1-[b-2]]).
law((ht_pairs(H, [a-1]), ht_del(H, z, _)), x, []).
law((ht_pairs(H, [a-1]), ht_put_new(H, a, 2)), x, []).
law((ht_pairs(H, [a-1]), ht_put_new(H, b, 2), ht_get(H, b, V)), V, [2]).
law((ht_pairs(H, [a-1]), ht_update(H, a, V, W), W = f(V), ht_get(H, a, X)), X, [f(1)]).
law((ht_pairs(H, [a-1]), ht_put(H, a, W, 0, V), W = V, ht_get(H, a, X)), V-X, [1-1]).
law((ht_pairs(H, [a-1]), ht_put(H, b, W, 0, V), W = V, ht_get(H, b, X)), V-X, [0-0]).
law((ht_new(H), ht_put(H, f(_), 1), ht_get(H, f(_), _)), x, []).
law((ht_new(H), ht_put(H, _, 1)), x, raises(instantiation_error)).
law((ht_new(H), fill(500, H), ht_size(H, N), ht_get(H, 377, V)), N-V, [500-377]).
law((ht_new(H), ( ht_put(H, a, 1), fail ; true ), ht_size(H, N)), N, [0]).
law((ht_new(H), ht_is_hashtable(H)), x, [x]).
law(ht_is_hashtable(foo), x, []).

law((random_between(3, 3, X)), X, [3]).
law((random_between(3, 2, _)), x, []).
law((random_between(1, 6, X), X >= 1, X =< 6), x, [x]).
law((random_between(a, 2, _)), x, raises(type_error(integer, a))).
law((random_member(X, [a])), X, [a]).
law((random_member(_, [])), x, []).
law((random_permutation([a, b, c], P), msort(P, S)), S, [[a, b, c]]).
law((random_permutation(P, [a, b, c]), msort(P, S)), S, [[a, b, c]]).
law((random_permutation(_, _)), x, raises(instantiation_error)).
law((randset(3, 10, S), length(S, N), sort(S, T), T == S), N, [3]).
law((randseq(3, 10, S), length(S, N), sort(S, T), length(T, M)), N-M, [3-3]).
law((random_select(X, [a], R)), X-R, [a-[]]).
law((random_subseq([a, b, c], S, R), append(S, R, L), msort(L, M)), M, [[a, b, c]]).
law((set_random(seed(42)), random(1, 1000, X), set_random(seed(42)), random(1, 1000, Y), X == Y), x, [x]).
law((X is random(1)), X, [0]).
law((X is random(10), X >= 0, X < 10), x, [x]).
law((X is random_float, X > 0, X < 1), x, [x]).
law((_ is random(0)), x, raises(domain_error(not_less_than_one, 0))).
law((random(X), X > 0, X < 1), x, [x]).
law(set_random(foo(1)), x, raises(domain_error(random_option, foo(1)))).

law((evaluable_property(sin(_), P)), P, [built_in, template(sin(_), float), iso]).
law((evaluable_property(max(_, _), built_in)), x, [x]).
law((evaluable_property(pi, result(R))), R, []).
law((evaluable_property(nosuch(_), _)), x, []).
law((current_arithmetic_function(sin(_))), x, [x]).
law((current_arithmetic_function(nosuch(_))), x, []).
law((current_arithmetic_function(1)), x, raises(type_error(callable, 1))).

law((list_to_rbtree([a-1, b-2], T), rb_lookup(a, V, T)), V, [1]).
law((list_to_rbtree([b-1, a-2], T), rb_keys(T, K)), K, [[a, b]]).
law((list_to_rbtree([a-1], T), rb_insert(T, b, 2, U), rb_visit(U, P)), P, [[a-1, b-2]]).
law((list_to_rbtree([a-1, b-2], T), rb_delete(T, a, U), rb_visit(U, P)), P, [[b-2]]).
law((list_to_rbtree([a-1, b-2, c-3], T), rb_next(T, a, K, V)), K-V, [b-2]).
law((list_to_rbtree([a-1, b-2, c-3], T), rb_max(T, K, V)), K-V, [c-3]).
law((list_to_rbtree([a-1, b-2], T), rb_update(T, a, V, W, U), W = f(V), rb_visit(U, P)), P,
     [[a-f(1), b-2]]).
law((list_to_rbtree([a-1, a-2], _)), x, [x]).
law((ord_list_to_rbtree([a-1, b-2], T), rb_size(T, N)), N, [2]).

% A heap gives out the pairs with the smallest keys first, of equal keys the last
% that came in.
taken(Heap, Pairs) :-
    ( get_from_heap(Heap, K, V, Rest) -> Pairs = [K-V|More], taken(Rest, More) ; Pairs = [] ).
law((empty_heap(H), heap_size(H, N), taken(H, L)), N-L, [0-[]]).
law((singleton_heap(H, k, v), heap_to_list(H, L)), L, [[k-v]]).
law((list_to_heap([3-c, 1-a, 2-b, 1-d], H), heap_size(H, N), taken(H, L)), N-L, [4-[1-d, 1-a, 2-b, 3-c]]).
law((list_to_heap([3-c, 1-a, 2-b, 1-d], H), heap_to_list(H, L)), L, [[1-d, 1-a, 2-b, 3-c]]).
law((list_to_heap([f(X)-1, 2.0-2, 2-3, a-4, "s"-5, Y-6], H), heap_to_list(H, L)), L-X-Y,
    [[Y-6, 2.0-2, 2-3, "s"-5, a-4, f(X)-1]-X-Y]).
law((list_to_heap([2-b, 1-a], H), min_of_heap(H, K, V), min_of_heap(H, K1, V1, K2, V2)),
     [K-V, K1-V1, K2-V2], [[1-a, 1-a, 2-b]]).
law((singleton_heap(H, k, v), min_of_heap(H, _, _, _, _)), x, []).
law((empty_heap(H), (min_of_heap(H, _, _) ; get_from_heap(H, _, _, _))), x, []).
law((list_to_heap([2-b, 1-a], H1), list_to_heap([1-c, 3-d], H2), merge_heaps(H1, H2, H), heap_size(H, N),
     heap_to_list(H, L)), N-L, [4-[1-c, 1-a, 2-b, 3-d]]).
law((list_to_heap([1-a, 2-b, 3-c, 2-d], H), delete_from_heap(H, K, b, R), heap_to_list(R, L)), K-L,
    [2-[1-a, 2-d, 3-c]]).
law((list_to_heap([1-a, 2-b], H), delete_from_heap(H, 1, V, R), heap_size(R, N)), V-N, [a-1]).
law((list_to_heap([1-a, 2-b], H), delete_from_heap(H, _, z, _)), x, []).
law((member(H, [heap(nil, 0), heap(t(a, 1, []), 1), heap(t(a, 1, [t(b, 2, [])]), 2), heap(nil, 1),
        heap(t(a, 1, [t(b, 0, [])]), 2), heap(nil, a), foo, _]), is_heap(H)), H,
    [heap(nil, 0), heap(t(a, 1, []), 1), heap(t(a, 1, [t(b, 2, [])]), 2)]).
law((numlist(1, 2000, L0), findall(K-x, (member(I, L0), K is I * 7919 mod 2003), L1), list_to_heap(L1, H),
     heap_to_list(H, L2), msort(L1, L3), L2 == L3), x, [x]).
law((member(L, [a, [a], [1-a|b]]), list_to_heap(L, _)), L, []).

hex(Text, Options, Hex) :- sha_hash(Text, Hash, Options), hash_atom(Hash, Hex).
law(hex(abc, [], H), H, [a9993e364706816aba3e25717850c26c9cd0d89d]).
law(hex("", [], H), H, [da39a3ee5e6b4b0d3255bfef95601890afd80709]).
law(hex(abc, [algorithm(sha224)], H), H, ['23097d223405d8228642a477bda255b32aadbce4bda0b3f7e36c9da7']).
law(hex(abc, [algorithm(sha256)], H), H,
    [ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad]).
law((hex(abc, [algorithm(sha384)], H), sub_atom(H, 0, 16, _, S), atom_length(H, N)), S-N,
    [cb00753f45a35e8b-96]).
law((hex(abc, [algorithm(sha512)], H), sub_atom(H, 0, 16, _, S), atom_length(H, N)), S-N,
    [ddaf35a193617aba-128]).
law((hex("é", [], A), hex([0xc3, 0xa9], [encoding(octet)], B), A == B), x, [x]).
law((hex([a, b, c], [algorithm(sha1), algorithm(sha256)], A), hex("abc", [algorithm = sha256], B), A == B), x,
    [x]).
law(sha_hash("\x100\", _, [encoding(octet)]), x, raises(representation_error(encoding))).
law(sha_hash(abc, _, [algorithm(md5)]), x, raises(domain_error(algorithm, md5))).
law(sha_hash(abc, _, [encoding(1)]), x, raises(type_error(atom, 1))).
law(sha_hash(12, _, []), x, raises(type_error(string, 12))).
law(sha_hash(_, _, []), x, raises(instantiation_error)).
law(hash_atom([0, 255, 16], H), H, ['00ff10']).
law(hash_atom(_, '00ff10'), x, raises(instantiation_error)).

:- initialization(( check_laws(libraries), halt )).
