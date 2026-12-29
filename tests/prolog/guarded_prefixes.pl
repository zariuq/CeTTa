% Failed pure prefixes can be skipped. An unsupported test, an open
% operand, a cut or a choice seen by a cleanup must keep its meaning.
:- use_module(laws).
:- use_module(library(dcg/basics)).
:- use_module(library(lists)).
:- dynamic noticed/1.
:- discontiguous law/3.

% This predicate can reject an input without entering the effectful tail.
report_digit(C,R) :- code_type(C,digit), assertz(noticed(C)), R=accepted.
drain(Xs) :- findall(X,retract(noticed(X)),Xs).
law((findall(R,report_digit(97,R),L),drain(Xs)),L-Xs,[[]-[]]).
law((report_digit(49,R),drain(Xs)),R-Xs,[accepted-[49]]).
% The first direct call links the built-in even when it fails. Its
% next execution can prove failure without running the assertion.
law((findall(R,report_digit(955,R),L),drain(Xs)),L-Xs,[[]-[]]).
law((findall(C,report_digit(C,_),Cs),drain(Xs),Xs==Cs,length(Cs,N)),N,[10]).
law(report_digit(compound(a),_),no,raises(type_error(character,compound(a)))).

% A prefix can reject all but the last clause, where the normal engine
% must still see both answers, including a repeated one.
choose(X,R) :- X==a, !, R=first.
choose(X,_) :- X==b, !, throw(b).
choose(X,_) :- X==c, !, fail.
choose(X,R) :- assertz(noticed(X)), (R=tail ; R=tail).
through(X,R) :- choose(X,R).
law(choose(a,R),R,[first]).
law(choose(b,_),no,throws(b)).
law(choose(c,_),no,[]).
law((findall(Y,choose(z,Y),L),drain(Xs)),L-Xs,[[tail,tail]-[z]]).
law((findall(Y,through(z,Y),L),drain(Xs)),L-Xs,[[tail,tail]-[z]]).
law((findall(Y,call(choose,z,Y),L),drain(Xs)),L-Xs,[[tail,tail]-[z]]).
law((findall(_,choose(z,no),L),drain(Xs)),L-Xs,[[]-[z]]).
law((findall(X-Y,(member(X,[z,a,c,z]),choose(X,Y)),L),drain(Xs)),L-Xs,
    [[z-tail,z-tail,a-first,z-tail,z-tail]-[z,z]]).
law((findall(X-Y,(choose(X,Y),X=a),L),drain([V]),var(V)),L,[[a-tail,a-tail]]).
law((findall(S,(call_cleanup(choose(z,_),D=done),(var(D)->S=early;S=D)),L),drain(Xs)),L-Xs,
    [[early,done]-[z]]).
law((call_cleanup(choose(a,X),D=done),D==done),X,[first]).
law((findall(Y,(freeze(Y,assertz(noticed(wake))),choose(z,Y)),L),drain(Xs)),L-Xs,
    [[tail,tail]-[z,wake,wake]]).

% A nested last clause does not mean the caller reached its last clause.
at_end(X) :- X==missing, !, fail.
at_end(X) :- X==enter.
outer(X,R) :- at_end(X), !, assertz(noticed(outer)), R=won.
outer(_,R) :- assertz(noticed(other)), R=lost.
law((outer(enter,Y),drain(Xs)),Y-Xs,[won-[outer]]).
law((outer(missing,Y),drain(Xs)),Y-Xs,[lost-[other]]).
law((outer(other,Y),drain(Xs)),Y-Xs,[lost-[other]]).
descend(N,R) :- N>0, !, M is N-1, descend(M,Q), assertz(noticed(N)), R=s(Q).
descend(_,R) :- R=base.
law((descend(3,Y),drain(Xs)),Y-Xs,[s(s(s(base)))-[1,2,3]]).
law(descend(a,_),no,raises(type_error(evaluable,a/0))).
law((findall(I,(between(1,600,I),choose(c,_)),L),drain(Xs)),L-Xs,[[]-[]]).

% A last clause and a visible choice are independent observations.
% Even with no more answers, SWI 10.1.21 leaves the second test of
% may/2 to a retry. The saved cleanup can see that pending retry.
passed(X,Y) :- X==skip, !, Y=skipped.
passed(_,Y) :- Y=direct.
may(X,Y) :- X==a, Y=one.
may(X,Y) :- X==b, Y=two.
wrap(X,Y) :- X==skip, !, Y=none.
wrap(X,Y) :- may(X,Y).
reject(X,_) :- X==skip, !, fail.
reject(_,Y) :- (Y=one ; Y=two).
law(call_cleanup(passed(z,Y),D=done),Y-D,[direct-done]).
law(call_cleanup(may(a,Y),D=done),Y-D,[one-_]).
law(call_cleanup(wrap(a,Y),D=done),Y-D,[one-_]).
law(call_cleanup(wrap(b,Y),D=done),Y-D,[two-done]).
law(call_cleanup(reject(z,Y),D=done),Y-D,[one-_,two-done]).
% A head that fits leaves a retry, even if its first body test will
% reject the input. A distinct constructor can exclude the head now.
later_type(_).
later_type(X) :- var(X).
later_tag(1).
later_tag(X) :- atom(X).
later_shape(a).
later_shape(b).
law(call_cleanup(later_type(1),D=done),D,[_]).
law(call_cleanup(later_type(_),D=done),D,[_,done]).
law(call_cleanup(later_tag(1),D=done),D,[_]).
law(call_cleanup(later_shape(a),D=done),D,[done]).
law((call_cleanup(later_type(1),D=done),var(D)),ok,[ok]).
law((call_cleanup(later_tag(1),D=done),var(D)),ok,[ok]).

% In a short dynamic scan a wildcard before two equal keys leaves
% a retry. The other column can decide the call with an open input.
:- dynamic early_wild/2, late_wild/2, free_first/2.
early_wild(t,1).
early_wild(_,2).
late_wild(t,1).
late_wild(t,2).
late_wild(_,3).
free_first(_,1).
free_first(_,2).
law((call_cleanup(early_wild(t,1),D=done),var(D)),ok,[ok]).
law(call_cleanup(late_wild(t,1),D=done),D,[done]).
law((call_cleanup(free_first(t,1),D=done),var(D)),ok,[ok]).
law(call_cleanup(free_first(_,1),D=done),D,[done]).
% Two concrete subfields can justify inspecting the second input.
% A pair of open tails under the same constructor cannot.
shapes([f(b),a],[]).
shapes(_-_,[a]).
shapes(_-_,[b]).
open_shapes([f(b),a],[]).
open_shapes(_-_,[_|_]).
open_shapes(_-_,[_|_]).
law((call_cleanup(shapes(X,[]),D=done),D==done),X,[[f(b),a]]).
law((call_cleanup(open_shapes(X,[]),D=done),var(D)),X,[[f(b),a]]).

law((freeze(T,fail),call_cleanup(passed(z,Y),D=done),attvar(T)),Y-D,[direct-done]).
law((freeze(T,fail),call_cleanup(wrap(a,Y),D=done),attvar(T)),Y-D,[one-_]).
law((freeze(T,fail),call_cleanup(reject(z,Y),D=done),attvar(T)),Y-D,[one-_,two-done]).
law((freeze(T,fail),phrase(string_without("x",S),[97,98,120],R),attvar(T)),S-R,
    [[97,98]-[120]]).
law((freeze(T,fail),call_cleanup(outer(other,Y),D=done),attvar(T),drain(Xs)),
    Y-D-Xs,[lost-done-[other]]).
law((freeze(T,fail),call_cleanup(outer(enter,Y),D=done),attvar(T),drain(Xs)),
    Y-D-Xs,[won-done-[outer]]).

% Delays belong to the variables they watch. The first call can
% resume after rejecting the prefix. The second must attempt the
% binding inside the box, run its hook, and backtrack before resuming.
isolated(X,Y) :- X==skip, !, Y=skipped.
isolated(X,Y) :- assertz(noticed(X)), Y=last.
inside(X,Y) :- X=box(1), !, Y=early.
inside(_,Y) :- Y=late.
law((freeze(T,fail),call_cleanup(isolated(z,Y),D=done),attvar(T),drain(Xs)),
    Y-D-Xs,[last-done-[z]]).
law((freeze(T,(assertz(noticed(tried)),fail)),call_cleanup(inside(box(T),Y),D=done),
     var(T),attvar(T),drain(Xs)),Y-D-Xs,[late-done-[tried]]).
law((freeze(T,assertz(noticed(tried))),call_cleanup(inside(box(T),Y),D=done),
     drain(Xs)),Y-D-T-Xs,[early-done-1-[tried]]).
law((freeze(T,fail),call_cleanup(inside(box(1),Y),D=done),attvar(T)),Y-D,[early-done]).

% The reading mode shares exactly the suffix after the maximal prefix.
law(phrase(digits(D),[48,49,10,50],R),D-R,[[48,49]-[10,50]]).
law(phrase(digits(D),[97,98],R),D-R,[[]-[97,98]]).
law(phrase(digits(D),[],R),D-R,[[]-[]]).
law(phrase(digits(D),[49,49],D),D,[]).
law(phrase(digits([49]),[49,50],R),R,[[50]]).
law((phrase(digits(D),[49,50,97|T],R),var(T),R==[97|T]),D,[[49,50]]).
law((phrase(digits([49,50]),Cs,[])),Cs,[[49,50]]).
law((freeze(D,assertz(noticed(wake))),phrase(digits(D),[49,50,51],[]),drain(Xs)),D-Xs,
    [[49,50,51]-[wake]]).
law(phrase(string_without("x",D),[65,66,120,67],R),D-R,[[65,66]-[120,67]]).
law(phrase(string_without("x",D),[120,65],R),D-R,[[]-[120,65]]).
law(phrase(string_without("",D),[65,66,120],R),D-R,[[65,66,120]-[]]).
law(phrase(string_without("β",D),[945,946,947],R),D-R,[[945]-[946,947]]).
law((phrase(string_without("x",D),[65|T],R),var(T),R==T),D,[[65]]).
law(phrase(string_without("x",[65]),[65,66],R),R,[[66]]).
law(phrase(string_without("x",[65,66]),Cs,[]),Cs,[[65,66]]).
law((freeze(D,assertz(noticed(wake))),phrase(string_without("x",D),[65,66,120],R),
     drain(Xs)),D-R-Xs,[[65,66]-[120]-[wake]]).
law(phrase(string_without([120|broken],_),[97],_),no,raises(type_error(list,broken))).
law(phrase(string_without("x",D),[65,120,65],D),D,[]).

% Unknown tails can supply another code. Test generation within an
% inference bound, so the unbounded cases cannot grow without limit.
continues(G) :- call_with_inference_limit(phrase(G,_,_),500,inference_limit_exceeded).
law(continues(digits(_)),yes,[yes]).
law(continues(xdigits(_)),yes,[yes]).
law(continues(nonblanks(_)),yes,[yes]).
law(continues(string_without("",_)),yes,[yes]).
law(continues(string_without("x",_)),no,[]).
law(continues(prolog_var_name('Abc')),yes,[yes]).
law(continues(csym(_)),yes,[yes]).
law(call_with_inference_limit(phrase(digits(_),[49,50|_],_),500,S),S,
    [inference_limit_exceeded]).
law(phrase(csym(abc),[97,98,99],R),R,[[],[]]).
law(phrase(csym(a),[97,98],R),R,[[98]]).
law(phrase(prolog_var_name('A1'),[_,_],_),no,[]).
law(phrase(prolog_var_name('A0'),[65,_,45],R),R,[[45]]).

:- initialization((check_laws(guarded_prefixes),halt)).
