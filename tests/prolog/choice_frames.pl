% Reading an alternative neither calls it nor changes the next answer.
:- use_module(laws).
:- dynamic item/1.
item(a).
item(b).
item(c).

:- discontiguous law/3.

branch(X) :-
    ( X=left ; X=right ), prolog_current_choice(C),
    prolog_choice_attribute(C,type,jump),
    prolog_choice_attribute(C,frame,F), prolog_current_frame(F),
    prolog_choice_attribute(C,pc,P), integer(P), P>0,
    prolog_frame_attribute(F,predicate_indicator,branch/1),
    prolog_frame_attribute(F,has_alternatives,true),
    garbage_collect, prolog_choice_attribute(C,frame,F), prolog_choice_attribute(C,pc,P),
    prolog_frame_attribute(F,argument(1),A), A==X.
law(once(branch(X)),X,[left]).

unseen(X,Next) :-
    item(X), prolog_current_choice(C),
    ( prolog_choice_attribute(C,type,clause) ->
        prolog_choice_attribute(C,frame,F), \+ prolog_choice_attribute(C,pc,_),
        prolog_choice_attribute(C,clause,R),
        prolog_frame_attribute(F,predicate_indicator,item/1),
        prolog_frame_attribute(F,goal,item(A)), A==X,
        prolog_frame_attribute(F,has_alternatives,true),
        garbage_collect, garbage_collect_clauses,
        prolog_choice_attribute(C,frame,F), prolog_choice_attribute(C,clause,R),
        prolog_frame_attribute(F,argument(1),Y), X==Y, clause(item(Next),true,R)
    ; Next=end ).
law(unseen(X,Y),X-Y,[a-b,b-c,c-end]).

foreign_choice(X) :-
    between(1,3,X), prolog_current_choice(C),
    prolog_choice_attribute(C,type,foreign),
    prolog_choice_attribute(C,frame,F), \+ prolog_choice_attribute(C,pc,_),
    prolog_frame_attribute(F,predicate_indicator,system:between/3),
    prolog_frame_attribute(F,goal,between(1,3,A)), A==X,
    garbage_collect, prolog_choice_attribute(C,frame,F),
    prolog_frame_attribute(F,argument(3),B), B==X.
law(foreign_choice(X),X,[1,2]).

catch_choice(X) :-
    catch((prolog_current_choice(C), prolog_choice_attribute(C,type,catch),
           prolog_choice_attribute(C,frame,F), \+ prolog_choice_attribute(C,pc,_),
           prolog_frame_attribute(F,predicate_indicator,system:catch/3),
           prolog_frame_attribute(F,has_alternatives,false),
           garbage_collect, prolog_choice_attribute(C,frame,F),
           prolog_frame_attribute(F,goal,G), G = catch(user:_,test,user:_), throw(test)),
          test,X=caught).
law(catch_choice(X),X,[caught]).

% The clause has not returned yet. Its name must also be the
% alternative's name, including through a collection.
active(a) :-
    prolog_current_frame(F), prolog_current_choice(C),
    prolog_choice_attribute(C,type,clause), prolog_choice_attribute(C,frame,F),
    garbage_collect, prolog_choice_attribute(C,frame,F),
    prolog_frame_attribute(F,goal,active(a)).
active(b).
law(active(X),X,[a,b]).

empty_alternative(X) :-
    ( prolog_current_frame(F), prolog_current_choice(C),
      prolog_choice_attribute(C,frame,F), prolog_choice_attribute(C,pc,P),
      garbage_collect, prolog_choice_attribute(C,pc,P), integer(P), X=first
    ; true ).
law((empty_alternative(X), (var(X) -> K=empty ; K=X)),K,[first,empty]).

% Two outstanding alternatives have different frames. Cutting the inner
% choice leaves only the outer one readable.
nested(X,Y) :-
    item(X), prolog_current_choice(C), prolog_choice_attribute(C,type,clause),
    prolog_choice_attribute(C,frame,F),
    between(7,8,Y), prolog_current_choice(D), prolog_choice_attribute(D,frame,G), F\==G,
    prolog_choice_attribute(D,parent,C), garbage_collect,
    prolog_frame_attribute(G,argument(3),A), A==Y,
    prolog_frame_attribute(F,argument(1),B), B==X,
    prolog_cut_to(C), garbage_collect,
    prolog_choice_attribute(C,frame,F), prolog_frame_attribute(F,argument(1),T), T==X.
law(nested(X,Y),X-Y,[a-7,b-7]).

% The caller no longer needs the argument. Its observed choice still does.
read_named(PI,Before,After) :-
    prolog_current_choice(C), prolog_choice_attribute(C,frame,F),
    prolog_frame_attribute(F,predicate_indicator,PI),
    prolog_frame_attribute(F,goal,G), copy_term(G,Before),
    garbage_collect, prolog_frame_attribute(F,goal,H), copy_term(H,After).
law(once((item(_),read_named(item/1,A,B))),A-B,[item(a)-item(a)]).
law(once((between(1,3,_),read_named(system:between/3,A,B))),A-B,
    [between(1,3,1)-between(1,3,1)]).

:- initialization((check_laws(choice_frames),halt)).
