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

% Only the outer call reads edge. The ordinary (non-incremental) guard makes
% an unnecessary recomputation visible in the answers of the inner call.
:- table (guarded/1, combined/2) as incremental.
guarded(X) :- other(on), number_(X).
combined(X, Y) :- guarded(X), edge(X, Y).
alongside(Warm, A, B, C, D) :-
    facts([1-2], [1]), assertz(other(on)),
    ( Warm == yes -> all(X, guarded(X), _) ; true ),
    all(X-Y, combined(X, Y), A), retractall(other(_)), assertz(edge(1, 3)),
    all(X, guarded(X), B), all(X-Y, combined(X, Y), C),
    assertz(number_(4)), all(X, guarded(X), D).
law(( member(W, [no, yes]), alongside(W, A, B, C, D) ), W-[A,B,C,D],
    [no-[[1-2],[1],[1-2,1-3],[]], yes-[[1-2],[1],[1-2,1-3],[]]]).

% A cycle shares reads in both directions. An unrelated table in the
% same search does not. A failed read is also a dependency.
:- table (from_left/1, from_right/1) as incremental.
from_left(X) :- number_(X).
from_left(X) :- from_right(X).
from_right(X) :- hidden(X).
from_right(X) :- from_left(X).
law(( facts([], []), all(X, from_left(X), A), assertz(hidden(1)), all(X, from_left(X), B),
      assertz(number_(2)), all(X, from_right(X), C), retractall(hidden(_)), all(X, from_left(X), D) ),
    [A,B,C,D], [[[],[1],[1,2],[2]]]).

% The predicate supplying the clauses can itself be the tabled goal.
:- dynamic([stored/1], [incremental(true)]).
:- table (stored/1, via_stored/1) as incremental.
via_stored(X) :- stored(X).
law(( retractall(stored(_)), abolish_all_tables, all(X, stored(X), A),
      assertz(stored(1)), all(X, via_stored(X), B), assertz(stored(2)), all(X, stored(X), C),
      retractall(stored(_)), all(X, via_stored(X), D) ),
    [A,B,C,D], [[[],[1],[1,2],[]]]).

% The dynamic declaration controls whether changes to the facts themselves
% are tracked. An incremental table alone can still read ordinary facts.
:- dynamic fixed_source/1.
:- table fixed_source/1 as incremental.
:- dynamic([tracked_source/1], [incremental(true)]).
:- table tracked_source/1.
law(( retractall(fixed_source(_)), retractall(tracked_source(_)), abolish_all_tables,
      assertz(fixed_source(1)), assertz(tracked_source(1)),
      all(X, fixed_source(X), A), all(X, tracked_source(X), B),
      assertz(fixed_source(2)), assertz(tracked_source(2)),
      all(X, fixed_source(X), C), all(X, tracked_source(X), D) ),
    [A,B,C,D], [[[1],[1],[1],[1,2]]]).

% Forgetting other entries preserves a completed chain and its revisions.
law(( facts([], [1]), assertz(other(on)), assertz(edge(1,2)), all(X-Y, combined(X,Y), A),
      all(X, word(1,X), _), all(X, word(2,X), _), abolish_table_subgoals(word(_,_)),
      all(X-Y, combined(X,Y), B),
      retractall(number_(_)), all(X-Y, combined(X,Y), C) ),
    [A,B,C], [[[1-2],[1-2],[]]]).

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
law(( filled, findall(X-Y, current_table(word(X,Y), _), Generals),
      findall(ok, current_table(word(X,X), _), Diagonal),
      findall(ok, current_table(word(1,a), _), Exact),
      findall(M, current_table(M:word(1,_), _), Modules) ),
    [Generals,Diagonal,Exact,Modules], [[[_-_],[],[],[user,user]]]).
law(( filled, findall(x, word(X,X), _), findall(ok, current_table(word(Y,Y), _), Repeated),
      findall(ok, current_table(word(_,_), _), General) ), [Repeated,General], [[[ok],[ok]]]).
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

% A retained answer is a substitution, with one renaming for its variables.
% Distinct occurrences of a compound must remain separately assignable.
:- table record_one/1, copies/2, token/2, shared_slot/1, choices/1.
record_one(box(4)).
copies(X,X) :- X = box(4).
token(X,X).
shared_slot(pair(S,S)) :- S = box(_).
choices(f(1)).
choices(f(_)).
choices(f(1)).
choices(pair(A,A)).
choices(pair(_,_)).
choices(pair(A,A)).
law((record_one(A),record_one(B),\+ same_term(A,B)), A-B, [box(4)-box(4)]).
law((copies(X,Y), \+ same_term(X,Y), setarg(1,X,9)), X-Y, [box(9)-box(4)]).
law((copies(X,Y), nb_setarg(1,X,9), copies(U,V)), [X,Y,U,V],
    [[box(9),box(4),box(4),box(4)]]).
law((shared_slot(pair(X,Y)), \+ same_term(X,Y), X=box(A), Y=box(B), A==B, A=7),
    X-Y, [box(7)-box(7)]).
law((token(X,Y), same_term(X,Y), Y=9), X, [9]).
law((findall(X,choices(X),Xs),length(Xs,N),
     member(f(A),Xs),var(A),member(pair(B,C),Xs),B==C,member(pair(D,E),Xs),D\==E),
    N,[4]).

% A growing recursive table, an open read across retirement and a query
% with two different occurrences of its own predicate.
:- table suffixes/2, tree_parts/2, sibling/1.
suffixes(X,X).
suffixes(X,Y) :- suffixes(X,Z), Z=[_|Y].
tree_parts(X,X).
tree_parts(Tree,Part) :- tree_parts(Tree,Node), Node=node_subterm(Part,_).
tree_parts(Tree,Part) :- tree_parts(Tree,Node), Node=node_subterm(_,Part).
sibling(1).
law((findall(R,suffixes([a,b,c],R),Results),msort(Results,Sorted)), Sorted,
    [[[],[a,b,c],[b,c],[c]]]).
law((suffixes([x,y,z],U), U=[x|T], suffixes([x,y,z],V), V=[y,z],
     \+ same_term(T,V), setarg(1,T,q)), V, [[y,z]]).
law((abolish_all_tables, once(sibling(1)),
     findall(Y, ( suffixes([1,2],Y), abolish_table_subgoals(sibling(_)), garbage_collect ), Old),
     findall(Y,suffixes([1,2],Y),Fresh), msort(Old,A), msort(Fresh,A)), A, [[[],[1,2],[2]]]).
law((T=node_subterm(node_subterm(a,b),node_subterm(b,c)),
     findall(X,tree_parts(T,X),All), sort(All,L)), L,
    [[a,b,c,node_subterm(a,b),node_subterm(b,c),node_subterm(node_subterm(a,b),node_subterm(b,c))]]).

% An overlapping edit becomes visible at a refresh. This holds even
% for a first subscription made after the public change, or a cached
% answer already consulted at the latest public generation.
other_query(G) :-
    setup_call_cleanup(engine_create(done,G,E),engine_next(E,done),engine_destroy(E)).
visible_numbers(L) :- all(X,through(X),L).
law(( facts([],[1]), transaction((other_query(assertz(number_(2))),visible_numbers(A))),
      visible_numbers(B) ), A-B, [[1]-[1,2]]).
law(( facts([],[1]), visible_numbers(A),
      snapshot((other_query((retract(number_(1)),assertz(number_(2)))),visible_numbers(B))),
      visible_numbers(C) ), A-B-C, [[1]-[1]-[2]]).
law(( facts([],[1]), visible_numbers(A),
      transaction((assertz(number_(2)),other_query(assertz(number_(3))),visible_numbers(B)),
                  (visible_numbers(C),other_query(assertz(number_(4))),visible_numbers(D)),gate),
      visible_numbers(E) ), [A,B,C,D,E], [[[1],[1,2],[1,2,3],[1,2,3],[1,2,3,4]]]).
law(( facts([],[]), all(X,from_right(X),A),
      transaction((other_query(assertz(hidden(2))),all(X,from_right(X),B))),
      all(X,from_right(X),C) ), A-B-C, [[]-[]-[2]]).
law(( facts([],[1]), visible_numbers(A),
      transaction((other_query(assertz(hidden(1))),visible_numbers(B)),visible_numbers(C),gate),
      visible_numbers(D) ), [A,B,C,D], [[[1],[1],[],[]]]).
law(( facts([],[1]), visible_numbers(A),
      transaction((other_query(assertz(number_(2))),visible_numbers(B),
                   abolish_table_subgoals(through(_)),garbage_collect_clauses,visible_numbers(C))),
      visible_numbers(D) ), [A,B,C,D], [[[1],[1],[1],[1,2]]]).
% A local observation cannot be invalidated by an edit that never
% became visible, a different key or an edit under a different owner.
:- table by_key/2 as incremental.
by_key(K,X) :- other(on), edge(K,X).
kept_answer(Change, L) :-
    facts([a-1],[]),assertz(other(on)),all(X,by_key(a,X),[1]),
    retractall(other(_)),call(Change),all(X,by_key(a,X),L).
law(kept_answer(other_query(snapshot(assertz(edge(a,2)))),L), L, [[1]]).
law(kept_answer(transaction(other_query(assertz(edge(b,2)))),L), L, [[1]]).
law(kept_answer(snapshot(other_query((assertz(edge(a,2),R),erase(R)))),L), L, [[1]]).
law(kept_answer(transaction(other_query(assertz(edge(a,2)))),L), L, [[]]).

:- initialization(( check_laws(current_tables), halt )).
