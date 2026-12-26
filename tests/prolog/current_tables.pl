% Tables that agree with the present facts: a table declared incremental or monotonic is computed again
% after a change of an incremental dynamic predicate that its answers come from, and only then. Other
% tables keep their answers.
:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(aggregate)).
:- use_module(library(random)).
:- discontiguous law/3.

:- dynamic([edge/2, number_/1, hidden/1], [incremental(true)]).
:- dynamic other/1.
:- table path/2 as incremental.
:- table top/1 as incremental.
:- table plain/1.
:- table grows/1 as monotonic.
:- table apart/1 as opaque.
:- table above_apart/1 as incremental.
:- table (through/1, missing/1) as (incremental, shared).
:- table best(_, max) as incremental.
:- table over_plain/1 as incremental.
:- table counted/1 as incremental.
:- table counted_above/1 as incremental.

path(X, Y) :- edge(X, Y).
path(X, Y) :- path(X, Z), edge(Z, Y).
top(X) :- path(1, X).
plain(X) :- other(X).
grows(X) :- number_(X).
apart(X) :- number_(X).
above_apart(X) :- apart(X).
through(X) :- helper(X).
helper(X) :- number_(X), \+ hidden(X).
missing(X) :- member(X, [1, 2, 3]), \+ number_(X).
best(k, X) :- number_(X).
over_plain(X) :- plain(X), number_(X).
counted(X) :- note(counted), number_(X).
counted_above(X) :- note(above), counted(X).
note(Key) :- nb_getval(Key, N0), N is N0+1, nb_setval(Key, N).

facts(Edges, Numbers) :-
    retractall(edge(_, _)), retractall(number_(_)), retractall(hidden(_)), retractall(other(_)),
    forall(member(X-Y, Edges), assertz(edge(X, Y))), forall(member(N, Numbers), assertz(number_(N))),
    abolish_all_tables.
all(T, G, L) :- findall(T, G, L0), sort(L0, L).

law(( facts([1-2, 2-3], []), all(X, top(X), A), assertz(edge(3, 4)), all(X, top(X), B), all(X, path(1, X), C),
      retract(edge(2, 3)), all(X, top(X), D), retractall(edge(_, _)), all(X, top(X), E), assertz(edge(1, 9)), all(X, path(1, X), F) ),
    [A, B, C, D, E, F], [[[2, 3], [2, 3, 4], [2, 3, 4], [2], [], [9]]]).
law(( facts([], [1]), assertz(other(1)), all(X, plain(X), A), all(X, grows(X), B), all(X, apart(X), C), all(X, above_apart(X), D),
      assertz(other(2)), assertz(number_(2)), all(X, plain(X), E), all(X, grows(X), F), all(X, apart(X), G), all(X, above_apart(X), H),
      retract(number_(1)), all(X, grows(X), I) ),
    [A, B, C, D, E, F, G, H, I], [[[1], [1], [1], [1], [1], [1, 2], [1], [1], [2]]]).
law(( facts([], [1, 2]), assertz(hidden(2)), all(X, through(X), A), all(X, missing(X), B), assertz(number_(3)), all(X, through(X), C),
      all(X, missing(X), D), retract(hidden(2)), all(X, through(X), E), asserta(hidden(1)), all(X, through(X), F) ),
    [A, B, C, D, E, F], [[[1], [3], [1, 3], [], [1, 2, 3], [2, 3]]]).
law(( facts([], [1, 2]), aggregate_all(max(X), best(k, X), A), assertz(number_(7)), aggregate_all(max(X), best(k, X), B) ), A-B, [2-7]).
law(( facts([], [1, 2]), assertz(other(1)), all(X, over_plain(X), A), assertz(other(2)), all(X, over_plain(X), B), retract(number_(1)),
      all(X, over_plain(X), C) ), [A, B, C], [[[1], [1], []]]).

% The inner table is complete before the outer one is computed, or is computed on the way.
law(( facts([1-2, 2-3], []), all(X, path(1, X), _), all(X, top(X), A), assertz(edge(3, 4)), all(X, top(X), B) ), A-B, [[2, 3]-[2, 3, 4]]).
law(( facts([], [1]), all(X, above_apart(X), A), assertz(number_(2)), all(X, above_apart(X), B), all(X, apart(X), C) ), [A, B, C], [[[1], [1], [1]]]).

% A transaction that fails, is aborted or was only a snapshot takes back what tables have followed.
law(( facts([], [1]), all(X, through(X), A), catch(transaction(( assertz(number_(2)), all(X, through(X), B0), nb_setval(seen, B0), throw(end) )), end, true),
      nb_getval(seen, B), all(X, through(X), C), snapshot(( assertz(number_(3)), all(X, through(X), D) )), all(X, through(X), E),
      transaction(( assertz(number_(4)), all(X, through(X), F) )), all(X, through(X), G) ),
    [A, B, C, D, E, F, G], [[[1], [1, 2], [1], [1, 3], [1], [1, 4], [1, 4]]]).

% A table is computed when it is called first and after a change of what it has read, not otherwise.
notes(L) :- nb_getval(counted, A), nb_getval(above, B), nb_setval(counted, 0), nb_setval(above, 0), L = A/B.
law(( facts([1-2], [1]), nb_setval(counted, 0), nb_setval(above, 0), all(X, counted_above(X), _), notes(A), all(X, counted_above(X), _), all(X, counted(X), _),
      notes(B), assertz(edge(5, 6)), assertz(other(5)), all(X, counted_above(X), _), notes(C), assertz(number_(2)), all(X, counted_above(X), L), notes(D),
      all(X, counted_above(X), L), notes(E) ), [A, B, C, D, E]-L, [[1/1, 0/0, 0/0, 1/1, 0/0]-[1, 2]]).

:- table counted_apart/1 as incremental.
counted_apart(X) :- note(above), apart(X).
law(( facts([], [1]), nb_setval(above, 0), all(X, counted_apart(X), A), assertz(number_(2)), all(X, counted_apart(X), B), nb_getval(above, N) ),
    A-B-N, [[1]-[1]-1]).

% A computation that ends with an error leaves no table behind.
:- table fragile/1 as incremental.
fragile(X) :- number_(X), ( X == bad -> throw(bad) ; true ).
law(( facts([], [1, bad]), catch(all(X, fragile(X), A), bad, A = failed), retract(number_(bad)), all(X, fragile(X), B), assertz(number_(2)),
      all(X, fragile(X), C) ), [A, B, C], [[failed, [1], [1, 2]]]).

% After each of many changes the table has what a search without tables finds.
closure(X, Ys) :- reached([X], [], Zs), sort(Zs, Ys).
reached([], Seen, Seen).
reached([X|Xs], Seen, Ys) :-
    findall(Y, ( edge(X, Y), \+ memberchk(Y, Seen) ), New0), sort(New0, New), append(New, Seen, Seen1), append(New, Xs, Xs1), reached(Xs1, Seen1, Ys).
change :-
    random_between(1, 8, X), random_between(1, 8, Y), random_between(1, 10, R),
    ( R =< 5 -> assertz(edge(X, Y)) ; R =< 7 -> ignore(retract(edge(X, _))) ; R =< 9 -> ignore(retract(edge(_, Y)))
    ; ignore(( transaction(( assertz(edge(X, Y)), findall(Z, path(X, Z), _), fail )) )) ).
law(( facts([], []), set_random(seed(17)), findall(I-X, ( between(1, 200, I), change, random_between(1, 8, X), all(Y, path(X, Y), A), closure(X, B), A \== B ), Wrong) ),
    Wrong, [[]]).

% Which tables there are, and how some of them are taken away: all whose goal unifies with the given one
:- table word/2, letter/1.
word(1, a). word(2, b).
letter(X) :- member(X, [a, b]).
filled :- abolish_all_tables, facts([1-2], [1]), forall(member(G, [word(_, _), word(1, _), word(2, _), letter(_), letter(a), path(1, _)]), findall(x, G, _)).
there(L) :- findall(G, current_table(user:G, _), L0), length(L0, N), findall(F, ( member(G, L0), functor(G, F, _) ), Fs0), msort(Fs0, Fs), L = N-Fs.
law(( filled, there(L) ), L, [6-[letter, letter, path, word, word, word]]).
law(( member(G, [word(1, _), word(3, _), word(_, _), letter(_), nobody(_), path(1, _), path(X, X)]), filled, abolish_table_subgoals(G), there(N-_), G =.. [F, A|_] ), F/A-N,
    [word/1-4, word/3-5, word/_-3, letter/_-4, nobody/_-6, path/1-5, path/_-5]).
law(( filled, findall(L, ( member(G, [abolish_module_tables(nobody), abolish_monotonic_tables, abolish_shared_tables, abolish_private_tables]), call(G), there(L-_) ), Ls) ), Ls, [[6, 6, 6, 0]]).
law(( filled, abolish_module_tables(user), there(L) ), L, [0-[]]).
law(( filled, word(1, X), abolish_table_subgoals(word(_, _)), word(1, Y) ), X-Y, [a-a]).
law(abolish_table_subgoals(_), x, raises(type_error(callable, user:_))).
law(abolish_table_subgoals(1), x, raises(type_error(callable, user:1))).

% What the declarations leave behind
:- table (first/1, second/2) as (incremental, shared).
:- table third/1 as subsumptive.
:- table fourth/1 as (monotonic, lazy).
:- table fifth/1 as (opaque, incremental).
:- table sixth/1 as (incremental, opaque).
:- table seventh/1 as (subsumptive, variant).
:- table eighth/1 as ((dynamic), incremental).
:- table ninth/1 as subgoal_abstract(0).
:- dynamic((tenth/1, eleventh/2) as (incremental, abstract(0))).
:- dynamic([twelfth/1 as volatile, thirteenth/1]).
first(1). second(1, 2). third(1). fourth(1). fifth(1). sixth(1). seventh(1). ninth(1).
of_tables(P) :- memberchk(P, [tabled(variant), tabled(subsumptive), tabled(incremental), tabled(shared), tabled(monotonic), incremental, monotonic, opaque, lazy,
                              abstract(_), (dynamic), (volatile)]).
law(( member(H, [first(_), second(_, _), third(_), fourth(_), fifth(_), sixth(_), seventh(_), eighth(_), ninth(_), tenth(_), eleventh(_, _), twelfth(_), thirteenth(_)]),
      functor(H, N, _), findall(P, ( predicate_property(H, P), of_tables(P) ), Ps0), sort(Ps0, Ps) ), N-Ps,
    [first-[incremental, tabled(incremental), tabled(shared), tabled(variant)], second-[incremental, tabled(incremental), tabled(shared), tabled(variant)],
     third-[tabled(subsumptive)], fourth-[lazy, monotonic, tabled(monotonic), tabled(variant)], fifth-[incremental, tabled(incremental), tabled(variant)],
     sixth-[opaque, tabled(variant)], seventh-[tabled(variant)], eighth-[(dynamic), incremental, tabled(incremental), tabled(variant)], ninth-[tabled(variant)],
     tenth-[(dynamic), incremental, abstract(0)], eleventh-[(dynamic), incremental, abstract(0)], twelfth-[(dynamic), (volatile)], thirteenth-[(dynamic)]]).
law(( member(H-P, [first(_)-tabled(incremental), first(_)-tabled(subsumptive), third(_)-tabled(subsumptive), sixth(_)-incremental]),
      ( predicate_property(H, P) -> A = yes ; A = no ) ), A, [yes, no, yes, no]).
law(( member(O, [foo, [incremental], "incremental", (incremental, foo)]), catch(table(nowhere/1 as O), error(E, _), true) ), E,
    [domain_error(table_option, foo), domain_error(table_option, [incremental]), domain_error(table_option, "incremental"), domain_error(table_option, foo)]).
law(table(nowhere/1 as _), x, raises(instantiation_error)).
law(table(nowhere/1 as (incremental, _)), x, raises(instantiation_error)).
law(dynamic(nowhere/1 as foo), x, raises(domain_error(predicate_option, foo))).
law(dynamic([nowhere/1], [incremental(maybe)]), x, raises(type_error(boolean, maybe))).

:- initialization(( check_laws(current_tables), halt )).
