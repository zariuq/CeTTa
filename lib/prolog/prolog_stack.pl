/* Detached observations of the current continuation. A frame reference
 * is useful while the caller is live. A trace contains copies and can
 * safely be examined after a return or exception. */
:- module(prolog_stack, [get_prolog_backtrace/2, get_prolog_backtrace/3,
                         prolog_stack_frame_property/2, backtrace/1,
                         print_prolog_backtrace/2, print_prolog_backtrace/3,
                         print_last_choicepoint/0, print_last_choicepoint/2]).
:- autoload(library(option), [option/3]).
:- autoload(library(error), [must_be/2]).
:- autoload(library(lists), [member/2]).
:- autoload(library(prolog_clause), [clause_info/4]).
:- autoload(library(prolog_breakpoints), ['$clause_term_position'/3]).
:- use_module(library(prolog_codewalk), []).
:- multifile stack_guard/1.
:- dynamic stack_guard/1.
:- create_prolog_flag(backtrace, true, [type(boolean),keep(true)]).
:- create_prolog_flag(backtrace_depth, 20, [type(integer),keep(true)]).
:- create_prolog_flag(backtrace_goal_depth, 3, [type(integer),keep(true)]).
:- create_prolog_flag(backtrace_show_lines, true, [type(boolean),keep(true)]).

get_prolog_backtrace(Max, Trace) :- get_prolog_backtrace(Max, Trace, []).
get_prolog_backtrace(Frame, Max, Trace) :-
    integer(Max), !, get_prolog_backtrace(Max,Trace,[frame(Frame)]).
get_prolog_backtrace(Max, Trace, Options0) :-
    must_be(integer,Max), '$options'(Options0,Options),
    option(frame(Start),Options,here),
    current_prolog_flag(backtrace_goal_depth,Default),
    option(goal_term_depth(Depth),Options,Default), must_be(integer,Depth),
    option(guard(Guard),Options,none),
    option(clause_references(References),Options,true),
    ( Depth > 0 -> Goals=true ; Goals=false ),
    '$frame_chain'(Start,Max,Goals,Frames),
    % A live goal can itself mention Trace. Finish detaching all of
    % the visible arguments before binding the output.
    snapshot(Frames,Depth,References,Guard,Detached),
    Trace = Detached.

snapshot([], _, _, _, []).
snapshot([frame(N,Where,Goal)|More],Depth,References,Guard,[frame(N,At,Copy)|Tail]) :-
    (   Depth > 0
    ->  ( nonvar(Goal), Goal = M:G
        -> shallow(G,Depth,Shape), Short = M:Shape
        ;  shallow(Goal,Depth,Short) ),
        copy_term_nat(Short,Copy)
    ;   Copy = 0
    ),
    (   References == false, Where = clause(Ref,PC)
    ->  clause_property(Ref,predicate(PI)), description(PI,Name),
        ( site_line(Ref,PC,File,Line) -> At=pred_line(Name,File:Line)
        ; At=call(PI) )
    ;   At=Where
    ),
    (   Guard \== none, indicator(Where,Called), matches(Guard,Called) -> Tail = []
    ;   snapshot(More,Depth,References,Guard,Tail)
    ).

description(Module:PI,Name) :-
    ( Module == user ; Module == system ), !, term_string(PI,Name).
description(PI,Name) :- term_string(PI,Name).

matches(Guard, PI) :- ( Guard == PI -> true ; PI = _:Plain, Guard == Plain ).

% Stop before traversing a hidden subtree. The bound also handles a
% rational argument with no last constructor.
shallow(T, D, S) :-
    (   var(T) -> S=T
    ;   atomic(T) -> S=T
    ;   D =< 0 -> S = ...
    ;   compound_name_arguments(T,Name,Args), E is D-1,
        children(Args,E,Shown), compound_name_arguments(S,Name,Shown)
    ).
children([], _, []).
children([A|As], D, [B|Bs]) :- shallow(A,D,B), children(As,D,Bs).

prolog_stack_frame_property(frame(Level,_,_),level(Level)).
prolog_stack_frame_property(frame(_,Where,_),predicate(PI)) :- indicator(Where,PI).
prolog_stack_frame_property(frame(_,_,G),goal(G)) :- G \== 0.
prolog_stack_frame_property(frame(_,clause(Ref,PC),_),location(File:Line)) :-
    site_line(Ref,PC,File,Line).
prolog_stack_frame_property(frame(_,pred_line(_,FileLine),_),location(FileLine)).

indicator(call(PI), PI).
indicator(foreign(PI), PI).
indicator(clause(Ref,_), PI) :- clause_property(Ref,predicate(PI)).

site_line(Ref,PC,File,Line) :-
    clause_property(Ref,file(File)),
    (   clause_info(Ref,File,Layout,_),
        catch('$clause_term_position'(Ref,PC,Path),error(domain_error(program_counter,_),_),fail),
        prolog_breakpoints:range(Path,Layout,Place), arg(1,Place,Offset),
        prolog_codewalk:line_of(File,Offset,Here,_)
    ->  Line=Here
    ;   clause_property(Ref,line_count(Line))
    ).

clause_goal_lines(Ref,PCs,File,Lines) :-
    clause_info(Ref,File,Layout,_),
    findall(PC-Line,
            ( member(PC,PCs),
              catch('$clause_term_position'(Ref,PC,Path),error(domain_error(program_counter,_),_),fail),
              prolog_breakpoints:range(Path,Layout,Place), arg(1,Place,Offset),
              prolog_codewalk:line_of(File,Offset,Line,_) ),
            Pairs),
    sort(Pairs,Lines), Lines = [_|_].

backtrace(Max) :- get_prolog_backtrace(Max,Trace), print_prolog_backtrace(user_error,Trace).
print_prolog_backtrace(Out,Trace) :- print_prolog_backtrace(Out,Trace,[]).
print_prolog_backtrace(Out,Trace,Options) :-
    current_prolog_flag(backtrace_show_lines,Default),
    option(subgoal_positions(Lines),Options,Default),
    option(show_files(How),Options,absolute),
    forall(member(Frame,Trace), print_frame(Frame,Out,Lines,How)).

print_frame(frame(N,Where,Goal),Out,Lines,How) :-
    ( Goal \== 0 -> Label=Goal ; indicator(Where,PI) -> Label=PI ; Where=pred_line(Label,_) ),
    format(Out,'  [~d] ~q',[N,Label]),
    (   Where = foreign(_) -> write(Out,' <foreign>')
    ;   ( Where=pred_line(_,File:Line)
        ; Where=clause(Ref,PC),
          ( Lines == true -> site_line(Ref,PC,File,Line)
          ; clause_property(Ref,file(File)), clause_property(Ref,line_count(Line)) ) )
    ->  ( How == basename -> file_base_name(File,Name) ; Name=File ),
        format(Out,' at ~w:~d',[Name,Line])
    ;   true
    ),
    nl(Out).

print_last_choicepoint :- prolog_current_choice(Choice), print_last_choicepoint(Choice,[]).
print_last_choicepoint(Choice,Options) :-
    option(stream(Out),Options,user_error),
    prolog_choice_attribute(Choice,type,Type),
    (   prolog_choice_attribute(Choice,clause,Ref), clause_property(Ref,predicate(PI))
    ->  format(Out,'Choice in ~q (~w)~n',[PI,Type])
    ;   format(Out,'Choice ~w (~w)~n',[Choice,Type])
    ).
