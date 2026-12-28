% Observe the original body at its source range, through choices and
% collections. The callback and the condition see the same variables.
:- use_module(laws).
:- use_module(library(prolog_clause)).
:- use_module(library(prolog_breakpoints)).
:- use_module(library(lists)).
:- multifile user:prolog_trace_interception/4.
:- dynamic seen/1, next_action/1.
:- discontiguous law/3.

user:prolog_trace_interception(Port,Frame,Choice,Action) :-
    garbage_collect,
    prolog_frame_attribute(Frame,goal,Goal),
    ( prolog_frame_attribute(Frame,parent,Parent),
      prolog_frame_attribute(Parent,goal,Caller) -> true ; Caller = none ),
    prolog_choice_attribute(Choice,type,_),
    assertz(seen(Port-Goal-Caller)),
    ( retract(next_action(A)) -> Action = A ; Action = leap ).

start(1).
start(2).
echo(_).
twice(X) :- echo(X),echo(X).
retrying(X) :- start(X),garbage_collect,echo(X).
committed(X) :- (X=a;X=b),echo(X),!.
conditional(X) :- (X==a -> echo(left) ; echo(right)).
negative(X) :- \+ start(X),echo(X).
held(X,Y) :- X=pair(A,B),echo(A),Y is A+B.
walk(X,Y) :- X>0,N is X-1,walk(N,Z),Y is Z+1.
walk(0,0).
end_value(X) :- echo(X).
singleton(X) :- echo(_),start(A),echo(A),X is A+1.
missing(X) :- start(X),echo(bad).

location(Head,Path,R,F,L,C,N) :-
    once(clause(Head,_,R)), clause_property(R,line_count(L)), clause_info(R,F,Layout,_),
    prolog_breakpoints:range(Path,Layout,Place),arg(1,Place,C),arg(2,Place,To),N is To-C.
place(Head,Path,I) :-
    location(Head,Path,_,F,L,C,N),
    ( Path == exit -> At is C+N ; At = C ),
    set_breakpoint(F,L,At,I).
with_site(Head,Path,I,Goal) :-
    setup_call_cleanup(place(Head,Path,I),once(Goal),delete_breakpoint(I)).

law(( location(twice(_),[2,2],Ref,File,L,C,N),
      setup_call_cleanup(set_breakpoint(File,L,C,I),
        ( set_breakpoint(File,File,L,C,J), I==J,
          findall(P,breakpoint_property(I,P),[file(File),line_count(L),character_range(C,N),clause(Ref)]),
          \+breakpoint_property(I,missing),set_breakpoint_condition(I,"X==a"),
          breakpoint_property(I,condition("X==a")) ),delete_breakpoint(I)),
      \+breakpoint_property(I,_) ), x,[x]).
law(set_breakpoint(missing,1,1,_), x,[]).
law(delete_breakpoint(no_such), x,raises(existence_error(breakpoint,no_such))).
law(set_breakpoint_condition(no_such,"true"),x,raises(existence_error(breakpoint,no_such))).
law(with_site(twice(_),[2,1],I,set_breakpoint_condition(I,42)),x,raises(type_error(string,42))).
law(with_site(twice(_),[2,1],I,
      (set_breakpoint_condition(I,"X==a"),catch(set_breakpoint_condition(I,"X+"),_,true),
       breakpoint_property(I,condition("X==a")))), x,[x]).

observe(Goal,Path,Condition,Answers,Hits) :-
    functor(Goal,Name,Arity), functor(Head,Name,Arity),
    with_site(Head,Path,I,
        ( ( Condition == none -> true ; set_breakpoint_condition(I,Condition) ),
          setup_call_cleanup(debug,findall(Goal,Goal,Answers),nodebug) )),
    findall(Event,retract(seen(Event)),Hits).

law(( with_site(twice(_),[2,2],_,twice(a)), \+seen(_) ),x,[x]).
law(observe(twice(x),[2,2],none,L,E),L-E,[[twice(x)]-[call-echo(x)-twice(x)]]).
law(observe(retrying(_),[2,2,2],none,L,E), L-E,
    [[retrying(1),retrying(2)]-[call-echo(1)-retrying(1),call-echo(2)-retrying(2)]]).
law(observe(retrying(_),[2,2,2],"X == 2",L,E), L-E,
    [[retrying(1),retrying(2)]-[call-echo(2)-retrying(2)]]).
law(observe(retrying(_),[2,2,2],"X == 3",L,E), L-E, [[retrying(1),retrying(2)]-[]]).
law(observe(committed(_),[2,2,1],none,L,E), L-E,
    [[committed(a)]-[call-echo(a)-committed(a)]]).
law(observe(conditional(a),[2,1,2],none,L,E),L-E,
    [[conditional(a)]-[call-echo(left)-conditional(a)]]).
law(observe(conditional(b),[2,2],none,L,E),L-E,
    [[conditional(b)]-[call-echo(right)-conditional(b)]]).
law(observe(negative(3),[2,1,1],none,L,E),L-E,
    [[negative(3)]-[call-start(3)-negative(3)]]).
law(observe(negative(1),[2,1,1],none,L,E),L-E,[[]-[call-start(1)-negative(1)]]).
law(observe(held(pair(3,4),_),[2,2,2],"B=4",L,E),L-E,
    [[held(pair(3,4),7)]-[call-(A is 3+4)-held(pair(3,4),A)]]).
law(observe(walk(3,_),[2,2,2,1],"N==1",L,E),L-E,
    [[walk(3,3)]-[call-walk(1,_)-walk(2,_)]]).
law(observe(twice(_),[2,1],"X = red",L,E),L-E,[[twice(red)]-[call-echo(red)-twice(red)]]).
law(observe(twice(_),[2,1],"X = red, fail",L,E),L-E,[[twice(_)]-[]]).
law(( observe(end_value(a),[1],none,L,E) ),L-E,[[end_value(a)]-[call-echo(a)-end_value(a)]]).
law(( observe(end_value(a),exit,none,L,[exit-end_value(a)-_]) ),L,[[end_value(a)]]).
law(( assertz(next_action(nodebug)), observe(retrying(_),[2,2,2],none,L,E) ),L-E,
    [[retrying(1),retrying(2)]-[call-echo(1)-retrying(1)]]).
law(observe(singleton(_),[2,2,2,1],"A==2",L,E),L-E,
    [[singleton(2),singleton(3)]-[call-echo(2)-singleton(_)]]).

% A debugger step owns a checkpoint. Retrying from the exit can undo
% an answer and ask for it again without doubling the caller's results.
step(How,Goal,Answers,Events) :-
    setup_call_cleanup(forall(member(A,How),assertz(next_action(A))),
        observe(Goal,[2,1],none,Answers,Events),
        retractall(next_action(_))).
law(step([continue],retrying(_),As,Es),As-Es,
    [[retrying(1),retrying(2)]-[call-start(X)-retrying(X),exit-start(1)-retrying(1)]]).
law(step([skip],retrying(_),As,Es),As-Es,
    [[retrying(1),retrying(2)]-[call-start(X)-retrying(X),exit-start(1)-retrying(1)]]).
law(step([continue,retry],retrying(_),As,Es),As-Es,
    [[retrying(1),retrying(2)]-[call-start(X)-retrying(X),exit-start(1)-retrying(1),
                                call-start(Y)-retrying(Y)]]).
law(step([continue,continue],retrying(_),As,Es),As-Es,
    [[retrying(1),retrying(2)]-[call-start(X)-retrying(X),exit-start(1)-retrying(1),
                                call-garbage_collect-retrying(1)]]).
law(step([skip],missing(3),As,Es),As-Es,
    [[]-[call-start(3)-missing(3),fail-start(3)-missing(3)]]).

:- initialization((check_laws(breakpoints),halt),main).
