% Transactional row notifications. Non-backtrackable observations let us
% see which revision was visible to a callback even after a failure.
:- use_module(laws).
:- use_module(library(lists)).
:- dynamic row/1.

log_item(X) :- nb_getval(events,L), nb_setval(events,[X|L]).
rows(L) :- findall(X,row(X),L).
observe(retractall,Mark) :- !, functor(Mark,K,1), log_item(K).
observe(Action,R) :-
    '$clause'(row(X),_,R,_), rows(L), log_item(Action-X-L).
collect(Action,R) :- garbage_collect, observe(Action,R), garbage_collect.
veto(Action,R) :- observe(Action,R), \+ '$clause'(row(b),_,R,_).
raise(Action,R) :- observe(Action,R), throw(veto).
bad_undo(Action,R) :- observe(Action,R), (Action=rollback(_) -> throw(undo) ; true).
also(Action,R) :-
    observe(Action,R),
    (Action==assertz, '$clause'(row(a),_,R,_) -> assertz(row(b)) ; true).
same_ref(Action,R) :-
    nb_getval(identity,Expected), R == Expected, observe(Action,R).
watch(Handler,G,Log,After) :-
    retractall(row(_)), assertz(row(z)), nb_setval(events,[]),
    setup_call_cleanup(prolog_listen(row/1,Handler),
        (catch(G,E,log_item(thrown(E))) -> true ; log_item(failed)),
        prolog_unlisten(row/1,Handler)),
    nb_getval(events,Rev), reverse(Rev,Log), nb_delete(events), rows(After).
batch(G) :- transaction(user:G,[bulk(true)]).
two :- assertz(row(a)), log_item(between), asserta(row(b)), log_item(end).
law(watch(observe,batch(two),L,S),L-S,
    [[between,end,assertz-a-[b,z,a],asserta-b-[b,z,a]]-[b,z,a]]).
law(watch(observe,transaction(user:two,[bulk(false)]),L,S),L-S,
    [[assertz-a-[z,a],between,asserta-b-[b,z,a],end]-[b,z,a]]).
law(watch(observe,batch((two,fail)),L,S),L-S,[[between,end,failed]-[z]]).
law(watch(observe,batch((two,throw(ball))),L,S),L-S,[[between,end,thrown(ball)]-[z]]).
law(watch(veto,batch(two),L,S),L-S,
    [[between,end,assertz-a-[b,z,a],asserta-b-[b,z,a],failed]-[z]]).
law(watch(raise,batch((assertz(row(a)),log_item(end))),L,S),L-S,
    [[end,assertz-a-[z,a],thrown(veto)]-[z]]).
law(watch(observe,batch((assertz(row(a),R),erase(R),log_item(end))),L,S),L-S,[[end]-[z]]).
law(watch(observe,batch((assertz(row(a),R),transaction(erase(R)),
                        transaction_updates([]),log_item(end))),L,S),L-S,[[end]-[z]]).
law(watch(collect,batch((assertz(row(a)),garbage_collect,retract(row(z)),
                         garbage_collect,asserta(row(c)))),L,S),L-S,
    [[assertz-a-[c,a],retract-z-[c,a],asserta-c-[c,a]]-[c,a]]).
law(watch(observe,batch((assertz(row(a)),retractall(row(_)),log_item(end))),L,S),L-S,
    [[start,end,end,retract-z-[]]-[]]).
law(watch(same_ref,batch((clause(row(z),true,R),nb_setval(identity,R),
                          erase(R),garbage_collect)),L,S),L-S,[[retract-z-[]]-[]]).
law(watch(also,batch((assertz(row(a)),log_item(end))),L,S),L-S,
    [[end,assertz-a-[z,a],assertz-b-[z,a,b]]-[z,a,b]]).
law(watch(observe,batch((assertz(row(a)),transaction(assertz(row(b))),
                         log_item(end))),L,S),L-S,
    [[end,assertz-a-[z,a,b],assertz-b-[z,a,b]]-[z,a,b]]).
law(watch(observe,batch((assertz(row(a)),batch(assertz(row(b))),fail)),L,S),L-S,
    [[failed]-[z]]).
law(watch(observe,batch((assertz(row(a)),\+transaction((assertz(row(b)),fail)),
                         log_item(end))),L,S),L-S,[[end,assertz-a-[z,a]]-[z,a]]).
law(watch(observe,( \+batch((assertz(row(a)),fail)), assertz(row(c)) ),L,S),L-S,
    [[assertz-c-[z,c]]-[z,c]]).
law(watch(collect,transaction((assertz(row(a)),fail)),L,S),L-S,
    [[assertz-a-[z,a],rollback(assertz)-a-[z],failed]-[z]]).
law(watch(collect,transaction((retract(row(z)),throw(stop))),L,S),L-S,
    [[retract-z-[z],rollback(retract)-z-[z],thrown(stop)]-[z]]).
law(watch(collect,snapshot(asserta(row(a))),L,S),L-S,
    [[asserta-a-[a,z],rollback(asserta)-a-[z]]-[z]]).
law(watch(observe,transaction((assertz(row(a)),retract(row(a)),fail)),L,S),L-S,
    [[assertz-a-[z,a],retract-a-[z,a],failed]-[z]]).
law(watch(observe,transaction((assertz(row(a)),\+transaction((retract(row(a)),fail)),
                               log_item(end))),L,S),L-S,
    [[assertz-a-[z,a],retract-a-[z,a],rollback(retract)-a-[z,a],end]-[z,a]]).
law(watch(bad_undo,transaction((assertz(row(a)),throw(original))),L,S),L-S,
    [[assertz-a-[z,a],rollback(assertz)-a-[z],thrown(original)]-[z]]).
law(watch(bad_undo,transaction((assertz(row(a)),fail)),L,S),L-S,
    [[assertz-a-[z,a],rollback(assertz)-a-[z],thrown(undo)]-[z]]).
law(transaction(user:true,[bulk(_)]),x,raises(instantiation_error)).
law(transaction(user:true,[bulk(yes)]),x,raises(type_error(bool,yes))).
law(transaction(user:true,[bulk(true,false)]),x,raises(type_error(option,bulk(true,false)))).
law(transaction(user:true,[_]),x,raises(instantiation_error)).
law(transaction(user:true,[bulk(true)|_]),x,raises(instantiation_error)).
law((member(Op,[bulk,bulk(1),bulk(on),bulk=true]),
     watch(observe,transaction(user:(assertz(row(a)),log_item(end)),[Op]),L,_)),
    L,[[end,assertz-a-[z,a]],[end,assertz-a-[z,a]],[end,assertz-a-[z,a]],[end,assertz-a-[z,a]]]).

:- initialization((check_laws(transaction_events),halt)).
