% As memory.pl, for what only the SWI profile has.

% Storage follows the messages still waiting. A reader interested in
% replies need not rescan the growing prefix of unrelated announcements.
mailbox_turns(N) :-
    message_queue_create(Q),
    forall(between(1,N,I),
        ( thread_send_message(Q,reply(I)), thread_get_message(Q,reply(I),[timeout(0)]) )),
    message_queue_property(Q,size(0)), message_queue_destroy(Q).

% What an operation notes for itself does not outlast it, also where nothing fails.
attributed_parts(N) :-
    put_attr(X,memory,1), T = f(X,_,g(a)),
    forall(between(1,N,_), ( term_attvars(T,Vs), Vs == [X] )).

% A trie that nothing refers to goes away with its entries.
tries(N) :-
    trie_new(Keep), trie_insert(Keep,kept),
    forall(between(1,N,I), ( trie_new(T), trie_insert(T,f(I),I) )),
    tries_in_turn(N), trie_gen(Keep,Key), Key == kept.
tries_in_turn(0) :- !.
tries_in_turn(N) :- trie_new(T), trie_insert(T,f(N),N), M is N-1, tries_in_turn(M).

% Neither keeping a queue in its own messages nor exchanging handles
% between two otherwise unused queues makes them permanent roots.
mailbox_cycles(N) :-
    message_queue_create(Keep), thread_send_message(Keep,ready),
    forall(between(1,N,_),
        ( message_queue_create(A), message_queue_create(B),
          thread_send_message(A,pair(B,B)), thread_send_message(B,A) )),
    garbage_collect, thread_get_message(Keep,ready,[timeout(0)]), message_queue_destroy(Keep).

selective_mail(N) :-
    message_queue_create(Q),
    forall(between(1,N,I),
        ( thread_send_message(Q,notice(I)), thread_send_message(Q,reply(I)) )),
    forall(between(1,N,I), thread_get_message(Q,reply(I),[timeout(0)])),
    message_queue_property(Q,size(N)),
    forall(between(1,N,I), ( thread_get_message(Q,Message,[timeout(0)]), Message == notice(I) )),
    message_queue_property(Q,size(0)), message_queue_destroy(Q).

% Dropping the last handle collects unstarted input, a suspended query
% holding itself, and a cycle through a separate mailbox. A query still
% observable by the caller must keep both its position and its template.
query_cycles(N) :-
    engine_create(X,(engine_yield(start),X=kept),Keep),
    engine_next(Keep,start),
    forall(between(1,N,_),
        ( engine_create(E,true,E), engine_post(E,E),
          engine_create(S,(engine_self(S),engine_yield(ready)),T),
          engine_next(T,ready),
          message_queue_create(Q), engine_create(V,thread_get_message(Q,V),U),
          thread_send_message(Q,U) )),
    garbage_collect, engine_next(Keep,kept), engine_destroy(Keep).

query_messages(N) :-
    engine_create(done,repeat_message(N),E),
    forall(between(1,N,I),engine_post(E,I,got(I))),
    engine_next(E,done), \+ engine_next(E,_), engine_destroy(E).
repeat_message(0) :- !.
repeat_message(N) :-
    engine_fetch(Value), engine_yield(got(Value)), M is N-1, repeat_message(M).

:- table(slow/2).
:- table(even/1).
:- table(odd/1).
:- table(reach/2).

% One root reads K independent tables. Each of those reads one source.
% Updating one source must leave the other answers available.
:- table (fan/2, item/1) as incremental.
fan(K, I) :- between(1, K, I), item(I).
item(I) :- source_name(I, P), call(P, I).
source_name(I, P) :- atom_concat(source_, I, P).
sources(N) :-
    K is N // 10,
    forall(between(1, K, I), (source_name(I, P), dynamic([P/1], [incremental(true)]),
                              Fact =.. [P,I], assertz(Fact))),
    findall(I, fan(K, I), L), length(L, K),
    source_name(K, Last), Gone =.. [Last,K], retract(Gone),
    findall(I, fan(K, I), Rest), length(Rest, J), J =:= K-1.

% Many keys can share one source. Inserting a disjoint range need not
% revisit every existing read once per insertion.
:- dynamic([cell/2], [incremental(true)]).
:- table lookup/2 as incremental.
lookup(K,V) :- cell(K,V).
keyed_reads(N) :-
    forall(between(1,N,I), assertz(cell(I,I))),
    forall(between(1,N,I), lookup(I,I)),
    forall(between(1,N,I), (K is I+N, assertz(cell(K,K)))),
    forall(between(1,N,I), lookup(I,I)),
    retract(cell(N,N)), \+ lookup(N,N).

pick(1). pick(2). pick(3).
use(X) :- nonvar(X).
churn(0, _) :- !.
churn(N, _) :- M is N - 1, churn(M, [M, M, M, M, M, M, M, M]).
churn(N) :- churn(N, []).
grow(0, []) :- !.
grow(N, [N|T]) :- M is N - 1, grow(M, T).
% Each member carries its position, without requesting the other members.
indexed_items(N) :-
    grow(N, Xs), forall(nth0(I,Xs,X), X =:= N-I),
    nth1(N, Xs, 1), \+ nth0(N, Xs, _).

% Each goal of one wide body reads only its two neighbours. A request
% for the enclosing frame keeps all arguments available at collection.
:- dynamic inspect_chain/1.
chain(0, X, X=0) :- !.
chain(N, X, (pass(X,N,Y,X),Rest)) :- M is N-1, chain(M,Y,Rest).
pass(N,N,M,N) :- M is N-1.
wide_goals(N) :- wide(garbage_collect,N).
wide_frame(N) :-
    wide((prolog_current_frame(F),garbage_collect,
          prolog_frame_attribute(F,predicate_indicator,inspect_chain/1)), N).
wide(Head,N) :-
    chain(N,X,Goals), assertz((inspect_chain(X) :- Head,Goals),Ref),
    inspect_chain(N), erase(Ref).

% The inner catcher sees X bound when the ball is raised.
bound_catcher(N) :-
    catch(catch((X = 1, churn(N), throw(ball(2))), ball(X), fail), ball(Y), true), Y == 2, var(X).
bound_catcher_outward(N) :-
    catch(catch((churn(N), between(1, 1, X), throw(ball(X))), other(_), fail), ball(X), true), X == 1.
between_in_findall(N) :-
    findall(X-L-Y, ( pick(X), L = [N|_], churn(N), between(1, 2, Y) ), R),
    length(R, 6), R = [1-[N|_]-1|_], last(R, 3-[N|_]-2).
% A variable is printed with the same name every time.
printed_name(N) :-
    findall(A, ( pick(_), churn(N), format(atom(A), "~w", [V]) ), [A, B, C]),
    A == B, B == C, var(V).
in_forall(N) :- forall(pick(X), (churn(N), X > 0)).
unread_in_forall(N) :- forall((pick(X), grow(N, _)), X > 0).
in_soft_condition(N) :- ( ( churn(N), pick(X) ) *-> X > 1 ; fail ), !, X == 2.
below_soft_condition(N) :- ( pick(X) *-> churn(N) ; fail ), X == 3, !.
below_sub_string(N) :-
    sub_string("abcd", B, 1, A, S), churn(N), S == "c", !, B-A == 2-1.
in_ignore(N) :- ignore((churn(N), fail)), ignore(churn(N)).

slow(N, X) :- churn(N), pick(X).
even(N) :- N =:= 0.
even(N) :- N > 0, churn(1000), M is N - 1, odd(M).
odd(N) :- N > 0, churn(1000), M is N - 1, even(M).
edge(1, 2). edge(2, 3). edge(3, 1). edge(3, 4).
reach(X, Y) :- edge(X, Y).
reach(X, Y) :- reach(X, Z), churn(2000), edge(Z, Y).
in_table(N) :- findall(X, slow(N, X), L), msort(L, M), M == [1, 2, 3].
below_table(N) :- findall(X, (slow(2, X), churn(N)), L), msort(L, M), M == [1, 2, 3].
% The answers of a table outlive the table while somebody reads them.
below_dropped_table(N) :-
    slow(2, X), ( X =:= 1 -> abolish_all_tables, fail ; churn(N) ), X =:= 3, !.
in_nested_tables(N) :- K is N // 1000, ( K mod 2 =:= 0 -> even(K) ; odd(K) ).
below_recursive_table(N) :-
    findall(Y, (reach(1, Y), churn(N)), L), msort(L, M), M == [1, 2, 3, 4].
table_in_catch(N) :- catch((slow(N, X), churn(N), X == 2), _, fail), !.

% A compound value of a global variable, replaced in every turn.
globals(N) :- settings(N), nb_getval(key, K), K == f(1, [1, 1, 1, 1]).
settings(0) :- !.
settings(N) :- nb_setval(key, f(N, [N, N, N, N])), nb_getval(key, K), K = f(N, _),
    M is N - 1, settings(M).
globals_below(N) :- pick(P), settings(N), P == 3, !.
globals_failing(N) :- failing(N), nb_getval(key, K), K == f(1, [1, 1, 1, 1]).
failing(0) :- !.
failing(N) :- ( nb_setval(key, f(N, [N, N, N, N])), fail ; true ), M is N - 1, failing(M).

% b_setval/2 with an alternative that is gone in the same turn.
assigned(N) :- assign(N), b_getval(key, K), K == f(1, [1, 1]).
assign(0) :- !.
assign(N) :- once(( pick(_), b_setval(key, f(N, [N, N])) )), M is N - 1, assign(M).
assigned_below(N) :- b_setval(key, none), pick(P), b_getval(key, K), K == none, assign(N), P == 3, !.
assigned_in_catch(N) :-
    b_setval(key, none), catch(( assign(N), throw(out) ), out, true), b_getval(key, K), K == none.

% Goals that wait for a variable nobody has any more, or no longer wait.
waits_forgotten(0) :- !.
waits_forgotten(N) :- freeze(_, true), M is N - 1, waits_forgotten(M).
waits_below(N) :- freeze(X, true), ( waits_forgotten(N), fail ; X = 1 ).
waits_in_stream(N) :- from(1, L), nth(N, L, X), X == N.
from(N, [N|T]) :- M is N + 1, freeze(T, from(M, T)).
nth(1, [X|_], X) :- !.
nth(N, [_|T], X) :- M is N - 1, nth(M, T, X).
waits_woken(0) :- !.
waits_woken(N) :- when(ground(X+Y), true), X = 1, Y = 2, M is N - 1, waits_woken(M).
waits_in_failure(N) :- forall(between(1, N, I), ( freeze(X, true), dif(X, Y), Y = I )).
different(0) :- !.
different(N) :- dif(X, Y), X = N, once(pick(_)), Y = none, M is N - 1, different(M).
attribute_replaced(N) :- put_attr(X, a, 0), replace(N, X), get_attr(X, a, V), V == 1.
replace(0, _) :- !.
replace(N, X) :- put_attr(X, a, N), M is N - 1, replace(M, X).
attribute_replaced_below(N) :- put_attr(X, a, 0), pick(P), replace(N, X), P == 3, !.

% An answer changes one attribute per input. Replaying all changes should
% not compare every new attribute with every old one.
:- table repaint/1.
paint([], _).
paint([X|Xs], V) :- put_attr(X, colour, V), paint(Xs, V).
painted([], _).
painted([X|Xs], V) :- get_attr(X, colour, V), painted(Xs, V).
colour:attr_unify_hook(_, _).
repaint(Xs) :- paint(Xs, red).
attribute_table(N) :-
    length(Xs, N), paint(Xs, blue), repaint(Xs), painted(Xs, red).

% An action registered and consumed in a loop leaves no growing history.
% Keeping the actions until an outer retry retains one copy per entry.
undo_step :- nb_getval(remaining, K), M is K-1, nb_setval(remaining, M).
undo_each(N) :-
    nb_setval(remaining,N), ( between(1,N,_), undo(undo_step), fail ; true ),
    nb_getval(remaining,0).
undo_batch(N) :-
    nb_setval(remaining,N), ( add_actions(N), garbage_collect, fail ; true ),
    nb_getval(remaining,0).
add_actions(0) :- !.
add_actions(N) :- undo(undo_step), M is N-1, add_actions(M).

% A redo re-enters all the suspended limits. The number of charged
% predicate calls and of open returns both grow with the nesting.
allowances(N) :- findall(X, nested_allowance(N,X), [a,b]).
nested_allowance(0,X) :- !, (X=a;X=b).
nested_allowance(N,X) :-
    M is N-1, call_with_inference_limit(nested_allowance(M,X), infinite, _).

% One alternative can serve many nested returns. Conversely, many
% sequential calls can each leave a different pending alternative.
% Retrying, cutting or closing them must not rescan all outer scopes.
nested_returns(N) :- findall(B, protected_answers(N,B), [left,right]).
protected_answers(0,B) :- !, (B=left;B=right).
protected_answers(N,B) :- M is N-1, setup_call_cleanup(true,protected_answers(M,B),true).
separate_returns(N) :- findall(done, pending_choices(N), [done]).
pending_choices(0) :- !.
pending_choices(N) :-
    M is N-1, setup_call_cleanup(true,(true;fail),true), pending_choices(M).
scoped_returns(N) :- once(protected_choices(N)), mutex_property(shared,status(unlocked)).
protected_choices(0) :- !.
protected_choices(N) :-
    M is N-1,
    with_mutex(shared,setup_call_cleanup(true,((true;fail),protected_choices(M)),true)).

% --- data in proportion to N --------------------------------------------------------

% A list of N items, or N handlers, wait while a built-in runs N times.
waiting_for_loop(N) :- grow(N, L), \+ ( times(N), between(1, 1, _), fail ), len(L, K), K == N.
waiting_for_failures(N) :-
    grow(N, L), ( times(N), between(1, 1, _), fail ; true ), len(L, K), K == N.
waiting_for_tests(N) :- grow(N, L), tests(N), len(L, K), K == N.
waiting_for_answers(N) :- grow(N, L), answers(N), len(L, K), K == N.
waiting_in_catch(N) :- catch((grow(N, L), churn(N), tests(N), len(L, K)), _, fail), K == N.
waiting_below(N) :- pick(P), grow(N, L), churn(N), answers(N), len(L, K), K == N, P == 2, !.
waiting_handlers(N) :- guarded(N).
guarded(0).
guarded(N) :- N > 0, catch(( \+ between(2, 1, _), M is N - 1, guarded(M) ), out(N, _), fail).
times(_).
times(N) :- N > 1, M is N - 1, times(M).
tests(0) :- !.
tests(N) :- \+ between(2, 1, _), M is N - 1, tests(M).
answers(0) :- !.
answers(N) :- findall(X, between(N, N, X), L), L == [N], M is N - 1, answers(M).
len([], 0).
len([_|T], N) :- len(T, M), N is M + 1.

% Both catchers are read when the ball passes, the outer one as it was at its mark.
bound_catcher_two(N) :-
    catch(catch(catch((X = 1, churn(N), throw(b(2))), other, true), b(X), fail), b(K), true),
    K == 2.

% Reopening costs one fresh term per iteration, and a chain of
% references must be releasable when its last consumer goes away.
snapshot_loop(0, _) :- !.
snapshot_loop(N, T) :-
    '$fast_record'(T, H), '$fast_recorded'(H, V), V == T,
    M is N-1, snapshot_loop(M,T).
snapshots(N) :- snapshot_loop(N,f([1,2,3,4],a)).
enclose(0, H, H) :- !.
enclose(N, H, Out) :-
    '$fast_record'(next(H), K), M is N-1, enclose(M,K,Out).
nested_snapshots(N) :-
    '$fast_record'(seed,R), enclose(N,R,S), garbage_collect,
    '$fast_recorded'(S, next(_)).
