% Observable lifetimes used by the PeTTa translator, loader and spaces.
% Run the same queries in one session, so leaked state remains visible.
:- dynamic(probe_live/1).
:- dynamic(probe_event/1).
:- dynamic(probe_row/1).
:- dynamic(probe_nested/1).

probe_scope(Reason, Goal) :-
    setup_call_cleanup(assertz(probe_live(on), Ref),
                       Goal,
                       (erase(Ref), assertz(probe_event(Reason)))).

probe_nested(X) :- probe_row(X).

probe(setup_failure) :-
    \+ setup_call_cleanup(fail, assertz(probe_event(ran)), assertz(probe_event(closed))),
    \+ probe_event(_).
probe(answers) :-
    findall(X-State, (probe_scope(answers, (X=first;X=last)), findall(T,probe_live(T),State)), Seen),
    Seen == [first-[on],last-[]].
probe(commit) :-
    probe_scope(commit, (X=a;X=b)), probe_live(on), !, X == a, \+ probe_live(_).
probe(failure) :-
    \+ probe_scope(failure, fail), \+ probe_live(_).
probe(exception) :-
    catch(probe_scope(exception, throw(ball)), E, \+ probe_live(_)), E == ball.
probe(cleanup_once) :-
    findall(E, probe_event(E), Events), Events == [answers,commit,failure,exception],
    setup_call_cleanup(true, true, fail).
probe(linked_box) :-
    Box = uses([]),
    setup_call_cleanup(nb_linkval(probe_uses, Box),
        ( nb_current(probe_uses, Alias), nb_setarg(1, Alias, [use(X,X)]),
          arg(1, Box, [use(Y,Z)]), Y == Z, Y \== X, X = bound, var(Y) ),
        nb_delete(probe_uses)),
    \+ nb_current(probe_uses, _).
probe(retry) :-
    Box = seen(_),
    ( nb_setarg(1, Box, true), fail ; arg(1, Box, Seen), Seen == true ).
probe(nested_boxes) :-
    Outer = uses([before]),
    setup_call_cleanup(nb_linkval(probe_uses, Outer),
        ( nb_current(probe_uses, Previous),
          catch(setup_call_cleanup(nb_linkval(probe_uses, uses([])), throw(stop),
                                   nb_linkval(probe_uses, Previous)), E, true),
          E == stop, nb_current(probe_uses, Restored),
          nb_setarg(1, Restored, [after]), Outer == uses([after]) ),
        nb_delete(probe_uses)),
    \+ nb_current(probe_uses, _).
probe(duplicates) :-
    assertz(probe_row(a), R1), assertz(probe_row(a), R2), R1 \== R2,
    erase(R1), \+ erase(R1), \+ clause(_, _, R1),
    findall(R, clause(probe_row(a),true,R), [Only]), Only == R2.
probe(original_head) :-
    asserta(probe_row(_), Ref), clause(probe_row(k), true, Ref),
    clause(Head, true, Ref), Head = probe_row(Y), var(Y), erase(Ref).
probe(private_predicate) :-
    db_snapshot_scope(S, catch(db_snapshot_call(S,probe_scope(unexpected,true)), E, true)),
    nonvar(E), E = error(permission_error(access,private_procedure,probe_scope/2),_).
probe(snapshot) :-
    assertz(probe_row(b)),
    db_snapshot_scope(S,
        ( retract(probe_row(b)), assertz(probe_row(c)),
          findall(X, db_snapshot_call(S,probe_row(X)), Direct),
          findall(X, db_snapshot_clause(S,probe_row(X),true), Heads),
          findall(X, db_snapshot_call(S,probe_nested(X)), Nested),
          findall(X, probe_row(X), Current) )),
    Direct == [a,b], Heads == Direct, Nested == [a,c], Current == Nested,
    catch(db_snapshot_call(S,probe_row(_)), Error, true),
    nonvar(Error), Error = error(existence_error(db_snapshot,S),_),
    catch(db_snapshot_clause(S,probe_row(_),true), Other, true),
    nonvar(Other), Other = error(existence_error(db_snapshot,S),_).

probe_all([]).
probe_all([Name|Names]) :-
    ( probe(Name) -> probe_all(Names) ; throw(failed(Name)) ).

petta_lifetimes :-
    probe_all([setup_failure, answers, commit, failure, exception, cleanup_once,
               linked_box, retry, nested_boxes, duplicates, original_head,
               private_predicate, snapshot]).
