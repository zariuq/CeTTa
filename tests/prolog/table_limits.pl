% Count distinct variants. The first overflowing occurrence terminates
% the producer after cleanup and contributes a single open substitution.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- dynamic event/1.
:- multifile prolog:tripwire/2.
:- dynamic prolog:tripwire/2.
:- table first/1 as max_answers(1), none/1 as max_answers(0).
:- table repeats/1 as max_answers(1), two/1 as max_answers(2).
:- table clean/1 as max_answers(1), fail_all/1 as max_answers(0).
:- table chain/1 as max_answers(2).
:- table limit/1, dependent/1.
:- table closed/1, becomes_certain/1, concrete/1.
first(X) :- member(X,[one,two,three]).
none(x).
repeats(a).
repeats(a).
two(X) :- member(X,[1,2]).
fail_all(_) :- fail.
chain(0).
chain(X) :- chain(Y), Y<4, X is Y+1.
clean(X) :- setup_call_cleanup(assertz(event(start)),
             (member(X,[a,a,b,c]),assertz(event(X))),assertz(event(end))).
dependent(X) :- first(X).
closed(a) :- assertz(event(first)).
closed(a) :- assertz(event(late)),throw(late).
becomes_certain(a) :- assertz(event(open)),undefined.
becomes_certain(a) :- assertz(event(proof)).
becomes_certain(a) :- assertz(event(late)).
concrete(_) :- assertz(event(general)).
concrete(a) :- assertz(event(specific)).
limit(X) :- member(X,[a,a,b,c]).
answers(G,A) :- findall(G-D,call_delays(G,D),A).

law(answers(first(_),A),A,[[first(one)-true,first(X)-(user:first(X))]]).
law(answers(none(_),A),A,[[none(X)-(user:none(X))]]).
law(answers(repeats(_),A),A,[[repeats(a)-true]]).
law(answers(two(_),A),A,[[two(1)-true,two(2)-true]]).
law(answers(fail_all(_),A),A,[[]]).
law(answers(first(two),A),A,[[first(two)-true]]).
law(answers(dependent(_),A),A,[[dependent(one)-true,dependent(X)-(user:dependent(X))]]).
law((answers(clean(_),A),answers(clean(_),B),A=@=B,findall(E,retract(event(E)),L)),L,[[start,a,a,b,end]]).
law((answers(chain(_),A),member(chain(X)-D,A),var(X),D\==true),yes,[yes]).
law((call_delays(answer_count_restraint,A),call_delays(radial_restraint,R)),A-R,
    [(system:answer_count_restraint)-(system:radial_restraint)]).
law((answers(closed(a),A),findall(E,retract(event(E)),L)),A-L,[[closed(a)-true]-[first]]).
law((answers(becomes_certain(a),A),findall(E,retract(event(E)),L)),A-L,
    [[becomes_certain(a)-true]-[open,proof]]).
law((answers(concrete(_),A),findall(E,retract(event(E)),L),length(A,N)),N-L,
    [2-[general,specific]]).
law((catch(answers(closed(_),_),E,true),findall(T,retract(event(T)),L)),E-L,[late-[first,late]]).
law(size_abstract_term(2,ret(g(f(a),h(b)),z(h(c))),T),T,[ret(g(f(a),_),z(h(c)))]).
law(size_abstract_term(0,ret(f(x),a),T),T,[ret(_,a)]).
law((size_abstract_term(1,r(X,g(X),X),Y),X=c),Y,[r(c,g(c),c)]).
law((X=f(X),size_abstract_term(2,ret(X),T)),T,[ret(f(f(_)))]).
law(size_abstract_term(1,X,Y),X-Y,[_-_]).
law(size_abstract_term(-1,x,_),yes,raises(domain_error(not_less_than_zero,-1))).
law((table(l/1 as max_answers(-1))),yes,raises(domain_error(nonneg_or_false,-1))).
law((table(l/1 as max_answers(_))),yes,raises(instantiation_error)).
law((table(l/1 as answer_abstract(wrong))),yes,raises(domain_error(nonneg_or_false,wrong))).
law(set_prolog_flag(max_answers_for_subgoal_action,fail),yes,raises(domain_error(restraint_action,fail))).
law(set_prolog_flag(max_table_subgoal_size_action,fail),yes,raises(domain_error(restraint_action,fail))).
law(set_prolog_flag(max_table_answer_size_action,abstract),yes,raises(domain_error(restraint_action,abstract))).
law(set_prolog_flag(max_answers_for_subgoal,-1),yes,raises(domain_error(not_less_than_zero,-1))).
law((set_prolog_flag(max_answers_for_subgoal,1),
     catch(limit(_),error(resource_error(tripwire(max_answers_for_subgoal,_)),_),F=blocked)),F,[blocked]).
law((abolish_table_subgoals(limit(_)),
     setup_call_cleanup(assertz((prolog:tripwire(W,_) :- user:assertz(event(W))),Ref),
                        answers(limit(_),Rows),erase(Ref)),
     findall(E,retract(event(E)),L)),Rows-L,
    [[limit(a)-true,limit(b)-true,limit(c)-true]-[max_answers_for_subgoal]]).
law((abolish_table_subgoals(limit(_)),set_prolog_flag(max_answers_for_subgoal_action,complete_soundly),
     current_prolog_flag(max_answers_for_subgoal_action,bounded_rationality),
     answers(limit(_),Rows)),Rows,[[limit(a)-true,limit(X)-(user:limit(X))]]).

:- initialization((check_laws(table_limits),halt),main).
