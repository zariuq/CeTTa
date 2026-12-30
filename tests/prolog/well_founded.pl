% Absence of a proof and a proof conditional on an open question differ.
:- use_module(laws).
:- use_module(library(wfs)).
:- use_module(library(lists)).
:- use_module(library(aggregate)).
:- discontiguous law/3.

:- table win/1.
move(a,b).
move(b,a).
move(b,d).
move(i,j).
move(j,i).
move(k,k).
win(X) :- move(X,Y), tnot(win(Y)).

law(win(a), yes, []).
law(call_delays(win(b),D), D, [true]).
law(call_delays(tnot(win(a)),D), D, [true]).
law(call_delays(tnot(win(b)),D), D, []).
law(call_delays(win(i),D), D, [win(i)]).
law(call_delays(tnot(win(i)),D), D, [tnot(win(i))]).
law(call_residual_program(win(i),P), P, [[(win(i):-tnot(win(j))), (win(j):-tnot(win(i)))]]).
law(call_residual_program(win(k),P), P, [[(win(k):-tnot(win(k)))]]).
law(call_residual_program(win(b),P), P, [[]]).
law((findall(X-D,call_delays(win(X),D),L), msort(L,S)), S,
    [[b-true,i-win(i),j-win(j),k-win(k)]]).
law((tnot(win(Z)),var(Z)), ok, []).
law(call_delays(tnot(move(a,_)),D), D, raises(permission_error(tnot,non_tabled_procedure,move/2))).
law(tnot(42), bad, raises(type_error(callable,user:42))).

:- table left_/0, right_/0, join_/0, either/0, plain/1, both/1, double/0.
left_ :- tnot(right_).
right_ :- tnot(left_).
join_ :- left_, right_.
either :- left_.
either :- right_.
alias :- left_.
plain(1) :- left_.
plain(2).
both(X) :- plain(X), left_.
double :- left_.
double.

law(call_delays(alias,D), D, [left_]).
law(call_delays(join_,D), D, [join_]).
law(call_residual_program(join_,P), P,
    [[(join_ :- right_,left_), (right_ :- tnot(left_)), (left_ :- tnot(right_))]]).
law(call_delays((left_,right_),D), D, [(right_,left_)]).
law(call_delays((left_,left_),D), D, [(left_,left_)]).
law(call_delays((left_,tnot(right_)),D), D, [(tnot(right_),left_)]).
law(call_delays(call_delays(left_,X),D), X-D, [left_-left_]).
law(call_delays((left_,call_delays(right_,Y)),D), Y-D, [right_-(left_,right_)]).
law(call_delays((left_,call_delays((right_,plain(1)),Y),garbage_collect),D),
    Y-D, [(plain(1),right_)-(left_,plain(1),right_)]).
law(call_delays((left_,call_delays((right_;true),Y),garbage_collect),D),
    Y-D, [right_-(left_,right_),true-left_]).
law(call_delays((call_delays(left_,_),right_),D), D, [(right_,left_)]).
law(call_delays(undefined,D), D, [system:undefined]).
% A collection observes successes. Reify inside the collection to retain
% the condition of each occurrence. Copied variables keep their restrictions.
law(call_delays(findall(ok,undefined,L),D), L-D, [[ok]-true]).
law(findall(ok-D,call_delays(undefined,D),L), L, [[ok-(system:undefined)]]).
law(call_delays(aggregate_all(count,undefined,N),D), N-D, [1-true]).
law((findall(X,dif(X,ban),[Y]),Y=ban), no, []).
law((findall(X,dif(X,ban),[Y]),Y=go), Y, [go]).
law((engine_create(ok,undefined,E),call_delays(engine_next(E,X),D),engine_destroy(E)),
    X-D, [ok-true]).
law((engine_create(ok-P,call_delays(undefined,P),E),engine_next(E,X),engine_destroy(E)),
    X, [ok-(system:undefined)]).
law((message_queue_create(Q),dif(X,ban),thread_send_message(Q,X),thread_get_message(Q,Y),
     message_queue_destroy(Q),Y=ban), no, []).
law(call_residual_program(undefined,P), P, [[]]).
law(call_delays(tnot(undefined),D), D, [tnot(system:undefined)]).
law(call_delays(not_exists(_),D), D, raises(instantiation_error)).
law(call_delays(not_exists(3),D), D, raises(type_error(callable,3))).
law(tnot(append(_,_,_)), bad, raises(permission_error(tnot,non_tabled_procedure,lists:append/3))).
law(call_delays((left_;true),D), D, [left_,true]).
law(call_delays(((left_,fail);true),D), D, [true]).
law(call_delays(catch((left_,throw(e)),e,true),D), D, [true]).
law(call_delays(double,D), D, [true]).
law(call_delays(tnot(double),D), D, []).
law((findall(X-D,call_delays(plain(X),D),L), msort(L,S)), S, [[1-plain(1),2-true]]).
law((findall(X-D,call_delays(both(X),D),L), msort(L,S)), S, [[1-both(1),2-both(2)]]).
law((abolish_all_tables, findall(X-D,answer_residual(plain(X),D),L)), L, [[]]).
law((once(call_delays(plain(_),_)), findall(X-D,answer_residual(plain(X),D),L), msort(L,S)),
    S, [[1-left_,2-true]]).
law((call_delays(either,_),answer_residual(either,R)), R, [(right_;left_)]).
law((call_delays((left_,right_),D),delays_residual_program(D,P)), P,
    [[(right_ :- tnot(left_)),(left_ :- tnot(right_))]]).
law(delays_residual_program(true,P), P, [[]]).

% An unbound head observes the existing rows in the selected module.
% No new table is created, and an unconstrained qualifier can range
% over distinct modules with procedures of the same name.
:- table scoped/1, family:scoped/1, quiet/0.
:- dynamic inspected/1.
scoped(here).
family:scoped(there).
quiet :- assertz(inspected(once)).
law((abolish_all_tables,findall(G-D,answer_residual(G,D),L),\+inspected(_)),L,[[]]).
law((once(scoped(_)),once(family:scoped(_)),quiet,once(plain(_)),
     findall(G-D,answer_residual(G,D),L),msort(L,S),findall(X,inspected(X),[once])),
    S,[[left_-tnot(right_),quiet-true,right_-tnot(left_),plain(1)-left_,plain(2)-true,scoped(here)-true]]).
law((findall(G-D,answer_residual(family:G,D),L)),L,[[scoped(there)-true]]).
law((findall(M-X,(answer_residual(M:G,true),G=scoped(X)),L),msort(L,S)),
    S,[[family-there,user-here]]).
law((findall(X,answer_residual(family:scoped(X),true),L),\+inspected(twice)),L,[[there]]).
law(answer_residual(move(_,_),_),ok,
    raises(permission_error(answer_residual,non_tabled_procedure,user:move(_,_)))).
law((abolish_all_tables,\+answer_residual(_,_),retract(inspected(once)),\+inspected(_)),ok,[ok]).

:- table unknown_value/1, relay_value/1, restricted/1.
unknown_value(X) :- tnot(unknown_value(X)).
relay_value(X) :- unknown_value(X).
restricted(X) :- unknown_value(X), X = a.

law(call_delays(unknown_value(X),D), X-D, [A-(user:unknown_value(A))]).
law(call_delays(tnot(unknown_value(X)),D), X-D, [_-(tnot(unknown_value(_)))]).
law(call_delays((unknown_value(X),garbage_collect,X=after),D), D, [user:unknown_value(after)]).
law(call_residual_program(relay_value(X),D), X-D,
    [A-[(relay_value(A):-unknown_value(A)), (unknown_value(A):-tnot(unknown_value(_)))]]).
law(call_residual_program(restricted(X),D), X-D,
    [a-[(restricted(a):-unknown_value(a)), (unknown_value(a):-tnot(unknown_value(B))),
        (unknown_value(B):-tnot(unknown_value(_)))]]).
law(call_delays(not_exists(left_),D), D, [tnot(left_)]).
law(call_delays(not_exists(plain(_)),D), D, []).
law(call_delays(not_exists(fail),D), D, [true]).
law(call_delays(not_exists(unknown_value(X)),D), X-D,
    [_-tnot(system:tabled_call(user:unknown_value(_)))]).

% Forgetting one open assumption withdraws exactly its dependent results.
% Reading another table after compaction cannot change this distinction.
:- table seed/1, other/0, above/0, option/0.
seed(_).
other :- tnot(other).
above :- join_.
option :- left_.
option :- other.

law((abolish_all_tables, above, abolish_table_subgoals(left_),
     findall(G,current_table(G,_),Gs)), Gs, [[]]).
law((abolish_all_tables, option, abolish_table_subgoals(left_),
     findall(G,current_table(G,_),Gs)), Gs, [[other]]).
law((abolish_all_tables, double, abolish_table_subgoals(left_),
     findall(G,current_table(G,_),Gs)), Gs, [[double]]).
law(call_delays((left_,abolish_table_subgoals(right_)),D), D, [undefined]).
law(call_delays((left_,abolish_all_tables,left_),D), D, [undefined]).
law(call_delays((tnot(left_),abolish_all_tables),D), D, [undefined]).
law(call_residual_program((left_,abolish_all_tables),P), P, [[]]).
law(call_delays((unknown_value(X),abolish_all_tables,garbage_collect,X=after),D),
    D, [undefined]).
law((abolish_all_tables, seed(0), seed(1), seed(2), left_, current_table(left_,H),
     abolish_table_subgoals(seed(_)), seed(3), current_table(left_,H),
     call_residual_program(left_,P)), P, [[(left_ :- tnot(right_)),(right_ :- tnot(left_))]]).
law((abolish_all_tables, seed(0), seed(1), seed(2),
     call_delays((left_,abolish_table_subgoals(seed(_)),seed(3)),D)), D, [left_]).
law((abolish_all_tables, seed(0), seed(1), seed(2),
     call_delays((left_,abolish_table_subgoals(seed(_)),seed(3),abolish_table_subgoals(right_)),D)),
    D, [undefined]).

% An independent child can finish before its caller. Acting on a
% provisional success would run the following unreachable branches.
:- table even_step/1, through_answer/0, through_absence/0, with_loop/0, depends_on_loop/0.
even_step(0).
even_step(X) :- X > 0, Y is X-1, tnot(even_step(Y)).
through_answer :- even_step(3), throw(provisional_answer).
through_absence :- tnot(even_step(4)), throw(provisional_absence).
with_loop :- with_loop.
with_loop :- tnot(even_step(5)).
depends_on_loop :- tnot(with_loop), throw(prematurely_empty).

law((abolish_all_tables,through_answer), yes, []).
law((abolish_all_tables,through_absence), yes, []).
law((abolish_all_tables,depends_on_loop), yes, []).
law((abolish_all_tables,call_delays(even_step(40),D)), D, [true]).
law((abolish_all_tables,call_delays(even_step(41),D)), D, []).

% The presence of any row is enough. An unanswered subgoal alone
% cannot settle this question while another row is still possible.
:- table candidate/1, available/0, reject/0.
candidate(a) :- left_.
candidate(b) :- even_step(2).
available :- candidate(_).
reject :- tnot(candidate(_)), throw(missed_witness).
law((abolish_all_tables,reject), yes, []).
law((abolish_all_tables,call_delays(available,D)), D, [true]).
law((abolish_all_tables,call_delays(tnot(candidate(_)),D)), D, []).

% A table records a substitution with the goals still waiting for its
% variables. Equal visible heads with different restrictions are distinct.
:- table restricted_value/1, either_constraint/1, delayed_pair/2, attributed/2,
         echo/1, attribute_value/2, related/2, keep_first/1, mixed_condition/1.
restricted_value(X) :- dif(X,ban).
either_constraint(X) :- dif(X,1).
either_constraint(X) :- dif(X,2).
either_constraint(X) :- dif(X,1).
delayed_pair(X,Y) :- freeze(X,(Y=ready)).
attributed(X,Y) :- put_attr(X,tag,pair(X,Y)).
echo(_).
attribute_value(X,Value) :- get_attr(X,tag,Value).
related(X,Y) :- get_attr(X,tag,pair(A,B)), A=learned, Y=B.
keep_first(X) :- restricted_value(X), X=ban.
mixed_condition(X) :- restricted_value(X), left_.
tag:attr_unify_hook(_,_).

law((restricted_value(X),X=ban), no, []).
law((restricted_value(X),X=valid), X, [valid]).
law(keep_first(_), no, []).
law((either_constraint(X),X=1), X, [1]).
law((either_constraint(X),X=3), X, [3,3]).
law((delayed_pair(X,Y),delayed_pair(A,B),garbage_collect,X=1,var(B),A=2), Y-B, [ready-ready]).
law((attributed(X,Y),get_attr(X,tag,pair(S,T)),S==X,T==Y), yes, [yes]).
law((put_attr(X,tag,red),attribute_value(X,A),put_attr(X,tag,blue),
     attribute_value(X,B),put_attr(X,tag,red),attribute_value(X,C)), values(A,B,C),
    [values(red,blue,red)]).
law((put_attr(X,tag,pair(A,B)),related(X,Y),garbage_collect,Y=back), A-B, [learned-back]).
law((freeze(X,(Y=old)),delayed_pair(X,Z),garbage_collect,X=go), Y-Z, [old-ready]).
law((call_delays(mixed_condition(X),D),attvar(X),X=go), D, [user:mixed_condition(go)]).
law((call_delays(mixed_condition(X),_),X=ban), no, []).
law(catch((call_delays(mixed_condition(_),D),delays_residual_program(D,_),Result=unexpected),
          error(type_error(free_of_attvar,user:mixed_condition(X)),_),
          (attvar(X), \+ (X=ban), Result=blocked)), Result, [blocked]).
law(delays_residual_program(_,_), no, raises(instantiation_error)).

% A mode-directed operation compares only answers with the same
% constrained inputs. The result position is not part of that key.
:- table cost(+,min), first_available(+,first), cheapest(+,lattice(least/3)).
cost(X,5) :- dif(X,banana).
cost(X,4) :- dif(X,apricot).
cost(X,7) :- dif(X,banana).
first_available(k,X) :- dif(X,banana).
first_available(k,X) :- dif(X,apricot).
cheapest(X,7) :- dif(X,banana).
cheapest(X,4) :- dif(X,banana).
least(X,Y,Z) :- Z is min(X,Y).

law((findall(N,(cost(X,N),X=apple),L), msort(L,S)), S, [[4,5]]).
law((cost(X,N),X=apricot), N, [5]).
law((cost(X,N),X=banana), N, [4]).
law((first_available(k,X),X=banana), no, []).
law((first_available(k,X),X=apricot), X, [apricot]).
law((cheapest(X,N),X=apple), N, [4]).
law((cheapest(X,_),X=banana), no, []).

% Group and value are separate projections. Copying a selected value
% keeps the sharing and constraints within the value.
:- table selected(+,first), kept(+,lattice(older/3)), colours(+,lattice(read_tags/3)).
selected(X,pair(X,X)).
kept(k,X) :- dif(X,banana).
kept(k,X) :- dif(X,apricot).
older(X,_,X).
colours(k,X) :- put_attr(X,tag,red).
colours(k,X) :- put_attr(X,tag,blue).
read_tags(X,Y,A-B) :- get_attr(X,tag,A), get_attr(Y,tag,B).

law((selected(X,P), P=pair(A,B), A==B, X\==A), yes, [yes]).
law((kept(k,X),X=banana), no, []).
law((kept(k,X),garbage_collect,X=apricot), X, [apricot]).
law(colours(k,V), V, [red-blue]).

:- initialization(( check_laws(well_founded), halt )).
