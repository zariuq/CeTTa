% A protected search yields each answer with its own status. Work in the
% caller between answers must not consume the protected call's next grant.
:- use_module(laws).
:- use_module(library(time)).
:- discontiguous law/3.

loop :- loop.
count(0) :- !.
count(N) :- M is N-1, count(M).
choice(a).
choice(b).
retry(X,R) :-
    call_with_inference_limit(choice(X), 3, R),
    count(100).
many(0,X) :- !, choice(X).
many(N,X) :-
    M is N-1, call_with_inference_limit(many(M,X), 4000, _).
other:(value(local)).
deep_first(X) :- loop, X=a.
deep_first(b).
shallow_first(b).
shallow_first(X) :- loop, X=a.
arc(a,b).
arc(a,c).
arc(b,d).
arc(c,d).
path(S,T,[S,T]) :- arc(S,T).
path(S,T,[S|Xs]) :- arc(S,M), path(M,T,Xs).

% A successful test in the first clause still has the second clause
% to try. The recursion also needs a return to the depth observer
% between a computed result and the arithmetic that uses it.
up(N,V) :- N =< 0, V = N.
up(N,V) :- N > 0, M is N-1, up(M,X), V is 1+X.
down(N,V) :- N > 0, M is N-1, down(M,X), V is 1+X.
down(N,V) :- N =< 0, V = N.
offset(N,R) :- A is N+2147483647, R=A.
larger(N,R) :- A is N+2147483648, R=A.
outward(N,R) :- R is N+1.
new_local(N,R) :- integer(N), A is 1+N, B is A-1, R=B.
existing(N,R) :- A is N+1, A is N+1, R=A.
composed(N,R) :- N > 1, N < 5, R is N+1.
copy_arg(N,R) :- copy_term(N,R).
differ(N) :- N \= 5.
with_check(N,R) :- unify_with_occurs_check(N,R).
local_var(X) :- var(X).
called_var(X) :- call(var(X)).
text_arg(X) :- string(X).
fraction(X) :- rational(X).
failed_guard(N) :- N > 0.
failed_guard(_).
failed_arm(N) :- (N > 0 ; true).
failed_inline(N) :- (N = 3 ; true).
failed_after(N) :- (N =:= 0, fail ; true).
failed_subcall(N) :- (no_proof(N) ; true).
no_proof(_) :- fail.
tried_again(N) :- N = 0.
tried_again(N) :- N =:= 0.
two_guards(N) :- (N < 0 ; N > 0 ; true).
indirect_check(N) :- (call(N = 3) ; true).
retry_after_copy(N) :- (garbage_collect, N < 0 ; true).
after_cut(N) :- (N =:= 0 -> ! ; false).

law(call_with_depth_limit(up(1,V),30,D), V-D, [1-3]).
law(call_with_depth_limit(up(2,V),3,D), V-D, [_-depth_limit_exceeded]).
law(call_with_depth_limit(up(300,V),400,D), V-D, [300-302]).
law(call_with_depth_limit(down(1,V),30,D), V-D, [1-3]).
law(call_with_inference_limit(up(0,V),100,R), V-R, [0-true]).
law(call_with_inference_limit(down(0,V),100,R), V-R, [0-!]).
law(call_with_inference_limit(up(1,V),100,R), V-R, [1-true]).
law(call_with_depth_limit(offset(4,X),1,D), X-D, [2147483651-1]).
law(call_with_depth_limit(larger(4,X),1,D), X-D, [_-depth_limit_exceeded]).
law(call_with_depth_limit(outward(4,X),1,D), X-D, [_-depth_limit_exceeded]).
law(call_with_depth_limit(new_local(4,X),1,D), X-D, [4-1]).
law(call_with_depth_limit(existing(4,X),1,D), X-D, [_-depth_limit_exceeded]).
law(call_with_inference_limit(composed(4,X),3,D), X-D, [_-inference_limit_exceeded]).
law(call_with_inference_limit(composed(4,X),4,D), X-D, [5-!]).
law(call_with_depth_limit(copy_arg(4,X),1,D), X-D, [_-depth_limit_exceeded]).
law(call_with_depth_limit(with_check(4,X),1,D), X-D, [_-depth_limit_exceeded]).
law(call_with_depth_limit(differ(4),1,D), D, [depth_limit_exceeded]).
law(call_with_depth_limit(local_var(_),1,D), D, [1]).
law(call_with_depth_limit(called_var(_),1,D), D, [depth_limit_exceeded]).
law(call_with_depth_limit(text_arg("x"),1,D), D, [1]).
law(call_with_depth_limit(fraction(1r3),1,D), D, [1]).

% Returning from a failed subcall to another arm resumes a predicate.
% Local failure in the same arm and trying its next clause are internal.
law(call_with_inference_limit(failed_guard(0),2,D),D,[!]).
law(call_with_inference_limit(failed_arm(0),2,D),D,[inference_limit_exceeded]).
law(call_with_inference_limit(failed_arm(0),3,D),D,[!]).
law(call_with_inference_limit(failed_inline(0),1,D),D,[!]).
law(call_with_inference_limit(failed_after(0),2,D),D,[!]).
law(call_with_inference_limit(failed_subcall(0),2,D),D,[inference_limit_exceeded]).
law(call_with_inference_limit(failed_subcall(0),3,D),D,[!]).
law(call_with_inference_limit(tried_again(0),1,D),D,[true,!]).
law(call_with_inference_limit(two_guards(0),4,D),D,[inference_limit_exceeded]).
law(call_with_inference_limit(two_guards(0),5,D),D,[!]).
law(call_with_inference_limit(indirect_check(0),2,D),D,[inference_limit_exceeded]).
law(call_with_inference_limit(after_cut(0),2,D),D,[!]).
law(call_with_inference_limit(retry_after_copy(0),50,D),D,[!]).

law(call_with_inference_limit(true, 1, R), R, [!]).
law(call_with_inference_limit(fail, 1, R), R, []).
law(call_with_inference_limit(true, 0, R), R, [inference_limit_exceeded]).
law(call_with_inference_limit(count(3), 4, R), R, [!]).
law(call_with_inference_limit(count(3), 3, R), R, [inference_limit_exceeded]).
law(call_with_inference_limit(count(50), infinite, R), R, [!]).
law(call_with_inference_limit(loop, 4000, R), R, [inference_limit_exceeded]).
law(call_with_inference_limit((repeat,fail), 100, R), R, [inference_limit_exceeded]).
law(call_with_inference_limit(other:value(X), 20, R), X-R, [local-!]).
law(retry(X,R), X-R, [a-true,b-!]).
law(call_with_inference_limit(choice(X), 20, !), X, [b]).
law(call_with_inference_limit((X=first;loop), 20, R), X-R,
    [first-true,_-inference_limit_exceeded]).
law(call_with_inference_limit((choice(X),!,true), 20, R), X-R, [a-!]).
law(( call_with_inference_limit(length(_,N), 1000, R), count(100), N =:= 100, ! ),
    R, [true]).
law(call_with_inference_limit(many(20,X), 4000, R), X-R, [a-true,b-!]).

% A smaller allowance does not buy additional time for its caller. An
% exception can be intercepted within the protected goal, just like throw.
law(call_with_inference_limit(
        (call_with_inference_limit(loop, 5, X), count(50)), 1000, R),
    X-R, [inference_limit_exceeded-!]).
law(call_with_inference_limit(
        (call_with_inference_limit(loop, 1000, _), count(50)), 40, R),
    R, [inference_limit_exceeded]).
law(call_with_inference_limit(catch(loop, E, true), 40, R),
    E-R, [inference_limit_exceeded-!]).
law(call_with_inference_limit(throw(ball), 40, _), x, throws(ball)).
law(call_with_inference_limit(throw(inference_limit_exceeded), 40, R),
    R, [inference_limit_exceeded]).
law(( call_with_inference_limit(
          setup_call_catcher_cleanup(true, loop, E, nb_setval(why,E)), 100, R),
      nb_getval(why, Why), nb_delete(why) ), Why-R,
    [exception(inference_limit_exceeded)-inference_limit_exceeded]).
law(call_with_inference_limit((garbage_collect, choice(X), garbage_collect), 1000, R),
    X-R, [a-true,b-!]).
law(call_with_inference_limit(true, _, _), x, raises(instantiation_error)).
law(call_with_inference_limit(true, -1, _), x, raises(domain_error(not_less_than_zero,-1))).
law(call_with_inference_limit(true, a, _), x, raises(domain_error(inference_limit,a))).
law(call_with_inference_limit(true, 1.5, _), x, raises(type_error(integer,1.5))).
law(call_with_inference_limit(_, 20, _), x, raises(instantiation_error)).
law(call_with_inference_limit(7, 20, _), x, raises(type_error(callable,7))).

% An unsuccessful deep branch does not exclude a later, shallower proof.
% After a successful answer, a new attempt can itself reach the bound.
law(call_with_depth_limit(true,0,R), R, [depth_limit_exceeded]).
law(call_with_depth_limit(fail,1,R), R, []).
law(call_with_depth_limit(count(3),4,R), R, [4]).
law(call_with_depth_limit(count(3),3,R), R, [depth_limit_exceeded]).
law(call_with_depth_limit(loop,10000,R), R, [depth_limit_exceeded]).
law(call_with_depth_limit((count(20);true),4,R), R, [5]).
law(call_with_depth_limit(deep_first(X),4,R), X-R, [b-5]).
law(call_with_depth_limit(shallow_first(X),4,R), X-R, [b-1,_-depth_limit_exceeded]).
law(call_with_depth_limit(path(a,d,Path),4,R), Path-R, [[a,b,d]-3,[a,c,d]-4]).
law(( between(1,8,N), call_with_depth_limit(path(a,d,P),N,R), integer(R), ! ),
    N-P, [3-[a,b,d]]).
law(call_with_depth_limit(once(count(2)),10,R), R, [4]).
law(call_with_depth_limit((count(2),count(1)),10,R), R, [4]).
law(call_with_depth_limit((garbage_collect,deep_first(X)),16,R), X-R, [b-17]).
law(call_with_depth_limit((X=bound,loop),10,R), X-R, [_-depth_limit_exceeded]).
law(call_with_depth_limit((call_with_depth_limit(loop,100,Y),count(2)),40,R),
    Y-R, [depth_limit_exceeded-4]).
law(call_with_inference_limit(call_with_depth_limit(loop,10000,_),100,R),
    R, [inference_limit_exceeded]).
law(call_with_depth_limit(throw(ball),5,_), x, throws(ball)).
law(call_with_depth_limit(true,-1,_), x, raises(domain_error(not_less_than_zero,-1))).
law(call_with_depth_limit(true,infinite,_), x, raises(type_error(integer,infinite))).
law(call_with_depth_limit(true,_,_), x, raises(instantiation_error)).
law(call_with_depth_limit(1,3,_), x, raises(type_error(callable,1))).

% Time limits commit to the first answer and leave no alarm for the
% caller. An enclosing deadline can expire during a nested wait.
law(call_with_time_limit(10,choice(X)), X, [a]).
law(call_with_time_limit(10,fail), x, []).
law(call_with_time_limit(10,other:value(X)), X, [local]).
law(call_with_time_limit(10,throw(ball)), x, throws(ball)).
law(call_with_time_limit(0,true), x, throws(time_limit_exceeded)).
law(call_with_time_limit(-1,true,ctx), x, throws(time_limit_exceeded)).
law(call_with_time_limit(_,true), x, raises(instantiation_error)).
law(call_with_time_limit(foo,true), x, raises(type_error(evaluable,foo/0))).
law(call_with_time_limit(1+1,true), x, raises(type_error(number,1+1))).
law(call_with_time_limit(10,3), x, raises(type_error(callable,3))).
law(call_with_time_limit(10,_), x, raises(instantiation_error)).
law(call_with_time_limit(0.01,sleep(0.2)), x, throws(time_limit_exceeded)).
law(call_with_time_limit(0.01,(X=bound,garbage_collect,sleep(0.2)),pair(X,X)),
    x, throws(time_limit_exceeded(pair(Y,Y)))).
law(call_with_time_limit(0.01,call_with_time_limit(5,sleep(0.2),inner),outer),
    x, throws(time_limit_exceeded(outer))).
law(call_with_time_limit(5,call_with_time_limit(0.01,sleep(0.2),inner),outer),
    x, throws(time_limit_exceeded(inner))).
law(call_with_time_limit(0.01,loop,search), x, throws(time_limit_exceeded(search))).
law(( catch(call_with_time_limit(0.01,sleep(0.2),expired), E, true),
      call_with_time_limit(5, choice(Y)) ), E-Y, [time_limit_exceeded(expired)-a]).

% Alarm delivery can be deferred while the loader is running directives.
:- initialization(main, main).
main :- check_laws(limits), halt.
