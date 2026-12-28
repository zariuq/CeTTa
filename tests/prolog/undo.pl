% The observable effects of crossing a registration on retry.
:- use_module(laws).
:- dynamic event/1, fact/1.

note(X) :- assertz(event(X)).
later(X) :- undo(note(X)).
events(List) :- findall(X, retract(event(X)), List).
commit_one :- later(one), !.
other:(register :- undo(recorded_here)).
other:recorded_here :- user:note(other).

% Registration is deterministic. A cut keeps the obligation for an
% enclosing rollback. A younger choice owns only the actions since it.
law((call_cleanup(undo(true), Done = yes), nonvar(Done)), Done, [yes]).
law(( (commit_one, note(now), fail ; true), events(L) ), L, [[now,one]]).
law(( (later(a), (later(b), fail ; later(c)), later(d), fail ; true),
      events(L) ), L, [[b,d,c,a]]).
law(( \+ (later(a), fail), events(L) ), L, [[a]]).
law(( (other:register, fail ; true), events(L) ), L, [[other]]).
law(( (assertz(fact(x), Ref), undo(erase(Ref)), fact(x), fail ; true),
      \+ fact(x) ), x, [x]).

% Variables are fresh at dispatch and sharing within an image survives.
law(( (later(f(A,A,B)), A = B, B = later, fail ; true), events(L) ),
    L, [[f(X,X,_)]]).
law(( (freeze(X, note(woke)), undo((X=go, note(done))), fail ; true),
      events(L) ), L, [[woke,done]]).
law(( (undo((note(one);note(two))), undo((note(failed),fail)), fail ; true),
      events(L) ), L, [[failed,one]]).
law(( findall(X, (between(1,3,X), later(X)), Xs), events(L) ),
    Xs-L, [[1,2,3]-[1,2,3]]).
law(( (call_cleanup((later(a),fail),note(clean)) ; true), events(L) ),
    L, [[a,clean]]).
law(( (call_cleanup(later(a),note(clean)),fail ; true), events(L) ),
    L, [[clean,a]]).
law(( nb_setval(undo_probe,old),
      ( b_setval(undo_probe,new), undo((nb_getval(undo_probe,V),note(V))), fail ; true ),
      events(L), nb_delete(undo_probe) ), L, [[old]]).

% Recovery observes the effects of the whole batch. A registration
% inside an action is an error, even under a meta-call.
law(( catch((later(a),throw(b)), b, note(recovered)), events(L) ),
    L, [[a,recovered]]).
law(( catch((undo(throw(a)),fail), E, note(caught(E))), events(L) ),
    L, [[caught(a)]]).
law(( undo(undo(true)), fail ), x, raises(permission_error(undo,goal,user:true))).
law(( undo(throw(x)), undo(throw(error(e,c))), fail ), x, raises(e)).
law(( catch((undo(throw(a)), later(b), fail), a, note(caught)), events(L) ),
    L, [[b,caught]]).

:- initialization(( check_laws(undo), halt )).
