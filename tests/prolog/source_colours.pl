:- use_module(laws).
:- use_module(library(prolog_colour)).
:- use_module(library(lists)).
:- dynamic span/3.
:- discontiguous law/3.

keep(Class, First, Length) :- assertz(span(Class,First,Length)).
% The observation is the ordered sequence of callback events.
query(Text) :- retractall(span(_,_,_)), once(prolog_colourise_query(Text,user,keep)).
source(Text, Sink, Options) :-
    retractall(span(_,_,_)),
    setup_call_cleanup(open_string(Text,S),
        prolog_colourise_stream(S,user,Sink,Options), close(S)).
sentence(Text,Term) :-
    retractall(span(_,_,_)),
    setup_call_cleanup(open_string(Text,S),
        prolog_colourise_term(S,user,keep,[subterm_positions(Term),current_variable('X')]),
        close(S)).
places(Class, Places) :- findall(I-N,span(Class,I,N),Unsorted), msort(Unsorted,Places).

% An expression changes interpretation at a goal, a constructor and
% a dictionary lookup. Offsets count characters, including quoted text.
law((query("X is sin(Y)+abs(-5)"),places(function,F),places(singleton,S),span(int,16,2)),
    F-S, [[5-3,11-1,12-3]-[0-1,9-1]]).
law((query("X = cos(pi)"),span(functor,4,3),span(atom,8,2),places(function,F)), F, [[]]).
law((query("V is foo(3)+D.key"),span(no_function,5,3),span(functor,13,1),
     span(atom,14,3),span(function,11,1)), ok, [ok]).
law((query("δ('λ', X, [f(X),Y])"),places(var,V),places(singleton,S),
     span(list,10,8),span(functor,11,1)), V-S, [[7-1,13-1]-[16-1]]).
law((query("X = tag{z:1,a:2}"),places(dict_key,K),places(dict_sep,S),places(int,I)),
    K-S-I, [[8-1,12-1]-[9-1,13-1]-[10-1,14-1]]).
law((query("(true ; once(fail))"),span(control,6,1),span(parentheses,0,19),
     span(goal(built_in,fail),13,4)), ok, [ok]).
law((query("X=1, Y=2"),places(control,C),places(int,N)), C-N, [[3-1]-[2-1,7-1]]).
law((query("foo(_X,X,Y,Y,_)"),places(singleton,S)), S, [[7-1]]).
law((query("go("),span(syntax_error(_,0-3),3,1)), found, [found]).
law((query("% hello\nfoo(X)."),span(comment(line),0,8),span(body,8,6)), ok, [ok]).
law((sentence("p(X) :- writeln(X), foo(Y).",P),places(current_variable,L),
     span(fullstop,26,1),P=term_position(0,26,5,7,[_,_])), L, [[2-1,16-1]]).
law((sentence("p(abc.",P),span(syntax_error(_,_),4,1)), P, [error_position(0,6,4)]).
law((source("a. b.\n",keep,[]),places(clause,C),places(fullstop,F)), C-F, [[0-1,3-1]-[1-1,4-1]]).
law((source(":- throw(unexpected).\ngood.",keep,[]),span(head(_,good),22,4)), ok, [ok]).

% The parser may see an operator without leaking it to the callback.
observe(Class,I,N) :-
    ( Class == clause, current_op(_,_,colour_join) -> throw(visible) ; keep(Class,I,N) ).
stop_on_clause(Class,_,_) :- ( Class == clause -> throw(stop) ; true ).
operator_source(":- op(600,xfx,colour_join).\na colour_join b.").
law((operator_source(S),source(S,observe,[]),span(head(_,colour_join(a,b)),_,_),
     \+ current_op(_,_,colour_join)), ok, [ok]).
law((operator_source(S),catch(source(S,stop_on_clause,[]),stop,Result=stopped),
     \+ current_op(_,_,colour_join)), Result, [stopped]).
law((source("a colour_join b.",keep,[operators([op(600,xfx,colour_join)])]),
     span(head(_,colour_join(a,b)),_,_),\+current_op(_,_,colour_join)), ok, [ok]).

:- initialization(( check_laws(source_colours), halt )).
