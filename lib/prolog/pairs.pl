:- module(pairs, [group_pairs_by_key/2, pairs_values/2, pairs_keys/2, pairs_keys_values/3,
                  transpose_pairs/2, map_list_to_pairs/3]).

:- meta_predicate map_list_to_pairs(2,+,-).

pairs_values([], []).
pairs_values([_-V|Ps], [V|Vs]) :- pairs_values(Ps, Vs).
pairs_keys([], []).
pairs_keys([K-_|Ps], [K|Ks]) :- pairs_keys(Ps, Ks).
pairs_keys_values([], [], []).
pairs_keys_values([K-V|Ps], [K|Ks], [V|Vs]) :- pairs_keys_values(Ps, Ks, Vs).

% Only adjacent identical keys form a group. Open keys remain distinct.
group_pairs_by_key([], []).
group_pairs_by_key([K-V|Ps], [K-[V|Vs]|Gs]) :-
    run(Ps, K, Vs, Rest),
    group_pairs_by_key(Rest, Gs).

run([K-V|Ps], Key, Vs, Rest) :- K == Key, !,
    Vs = [V|Tail], run(Ps, Key, Tail, Rest).
run(Rest, _, [], Rest).

% The values become the keys, in their standard order.
transpose_pairs(Pairs, Transposed) :-
    pairs_keys_values(Pairs, Ks, Vs),
    pairs_keys_values(Swapped, Vs, Ks),
    keysort(Swapped, Transposed).

% Each element after the key that calling F on it gives.
map_list_to_pairs(_, [], []).
map_list_to_pairs(F, [X|Xs], [K-X|Ps]) :- call(F, X, K), map_list_to_pairs(F, Xs, Ps).
