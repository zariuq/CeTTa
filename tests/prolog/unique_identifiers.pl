:- use_module(laws).
:- use_module(library(uuid)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Universally unique identifiers. */

/* The new ones say that they are random, and differ. */
law(( uuid(X), atom(X), is_uuid(X), uuid_property(X, version(V)), sub_atom(X, 14, 1, _, A),
     sub_atom(X, 19, 1, _, B), ( memberchk(B, ['8', '9', a, b]) -> R = right ; R = B ),
     downcase_atom(X, Y), ( X == Y -> S = small ; S = capital ) ), [V, A, R, S],
    [[4, '4', right, small]]).
law(( findall(X, ( between(1, 2000, _), uuid(X) ), L), sort(L, M), length(M, N) ), N, [2000]).
law(( uuid(X, [format(integer)]), N is msb(X), ( integer(X), N < 128, N > 60 -> R = right ; R = X ),
     V is X >> 76 /\ 15, W is X >> 62 /\ 3 ), [R, V, W], [[right, 4, 2]]).
law(( member(Os, [[], [version(4)], [format(atom)], [version(4), format(integer)], [other(1)]]),
     uuid(X, Os), ( integer(X) -> K = integer ; is_uuid(X) -> K = uuid ; K = X ) ), K,
    [uuid, uuid, uuid, integer, uuid]).
law(( member(Os, [[version(1)], [version(3)], [version(5), url('http://a')], [version(a)],
     [format(string)], [format(other)]]), catch(uuid(_, Os), error(E, _), true) ), E,
    [domain_error(uuid_options, [version(1)]), domain_error(uuid_options, [version(3)]),
     domain_error(uuid_options, [version(5), url('http://a')]),
     domain_error(uuid_options, [version(a)]), domain_error(uuid_options, [format(string)]),
     domain_error(uuid_options, [format(other)])]).

law(( member(X, ['f81d4fae-7dec-11d0-a765-00a0c91e6bf6', 'F81D4FAE-7DEC-11D0-A765-00A0C91E6BF6',
     "f81d4fae-7dec-11d0-a765-00a0c91e6bf6", 'f81d4fae7dec11d0a76500a0c91e6bf6',
     'g81d4fae-7dec-11d0-a765-00a0c91e6bf6', 'f81d4fa-e7dec-11d0-a765-00a0c91e6bf6',
     'f81d4fae-7dec-11d0-a765-00a0c91e6bf67', '', a, 1, _, f(x)]),
     ( is_uuid(X) -> R = yes ; R = no ) ), R, [yes, yes, no, no, no, no, no, no, no, no, no, no]).
law(( member(X, ['f81d4fae-7dec-11d0-a765-00a0c91e6bf6', '886313e1-3b8a-5372-9b90-0c9aee199e5d',
     '6BA7B810-9DAD-11D1-80B4-00C04FD430C8', abc]), findall(P, uuid_property(X, P), Ps) ), Ps,
    [[version(1), time(854991792.216875)], [version(5)], [version(1), time(886630433.1511824)], []]).
law(( member(G, [uuid(_), uuid(_, [format(integer)]), is_uuid('6ba7b810-9dad-11d1-80b4-00c04fd430c8'),
     uuid_property('6ba7b810-9dad-11d1-80b4-00c04fd430c8', version(1))]), call_cleanup(G, D = yes),
     D == yes ), x, [x, x, x, x]).

:- initialization(( check_laws(unique_identifiers), halt )).
