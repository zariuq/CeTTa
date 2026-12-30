:- use_module(laws).
:- use_module(library(lists)).
:- use_module(library(prolog_debug)).
:- use_module(library(prolog_trace)).
:- discontiguous law/3.

/* Spy points, traps and trace points: the messages tell what is set and what passes. */
:- multifile user:message_hook/3, user:prolog_trace_interception/4.
:- dynamic told/1, stopped/1.
user:message_hook(Message, Kind, _) :- memberchk(Kind, [informational,information,debug]), short(Message, Short), assertz(told(Short)).
short(frame(_:Goal, trace(Port, Call)), Port-Goal) :- !, get_dict(level, Call, Level), integer(Level), get_dict(start, Call, _).
short(trap(_, Error, _, _), trap(Error)) :- !.
short(notrap(Traps), notrap(Errors)) :- !, findall(E, member(exception(_, E, _, _), Traps), Errors).
short(trapping(Traps), trapping(Errors)) :- !, findall(E, member(exception(_, E, _, _), Traps), Errors).
short(Message, Message).
user:prolog_trace_interception(Port, Frame, _, nodebug) :-
    prolog_frame_attribute(Frame, goal, Goal), strip_module(Goal, _, Plain), functor(Port, Name, _), assertz(stopped(Name-Plain)).
tells(Goal, Told) :-
    retractall(told(_)), ( catch(Goal, E, true) -> true ; E = failed ), findall(T, retract(told(T)), Told0),
    ( nonvar(E) -> ( E = error(F, _) -> true ; F = E ), append(Told0, [F], Told) ; Told = Told0 ).

p(X) :- q(X), r(X).
q(1).
q(2).
r(2).
twice(X, Y) :- Y is 2*X.
len([], 0).
len([_|T], N) :- len(T, M), N is M+1.
:- dynamic d/1.
d(1).

% Trace points
law(( tells(trace(p/1), A), tells(p(_), B), tells(trace(p/1, -all), C), tells(p(_), D) ), [A,B,C,D],
    [[[trace(user:p(_), [all])], [call-p(_), exit-p(2)], [trace(user:p(_), [])], []]]).
law(( tells(trace(q/1, [call,exit]), A), tells(p(_), B), tells(trace(q/1, [+redo,-call]), C), tells(p(_), D),
      tells(notraceall, E) ), [A,B,C,D,E],
    [[[trace(user:q(_), [call,exit])], [call-q(_), exit-q(1), exit-q(2)], [trace(user:q(_), [exit,redo])],
      [exit-q(1), redo-q(1), exit-q(2)], [trace(user:q(_), [])]]]).
law(( tells(trace(r/1), _), tells(r(1), A), tells(r(2), B), tells(notraceall, _) ), A-B, [[call-r(1), fail-r(1), failed]-[call-r(2), exit-r(2)]]).
law(( tells(trace(twice(X,Y), [call(X>1),exit(Y>4)]), _), tells(twice(1,_), A), tells(twice(2,_), B), tells(twice(3,_), C),
      tells(notraceall, _) ), [A,B,C], [[[], [call-twice(2,_)], [call-twice(3,_), exit-twice(3,6)]]]).
law(( tells(trace(len/2, call), _), tells(len([a,b],_), A), tells(notraceall, _) ), A, [[call-len([a,b],_), call-len([b],_), call-len([],_)]]).
law(( tells(trace(p/1, call), _), tells(trace(d/1, [exit,fail]), _), tracing(user:p(_), A), tracing(user:d(_), B),
      tells(list_tracing, L), tells(notraceall, _), \+ tracing(user:p(_), _) ), [A,B,L],
    [[[call], [exit,fail], [tracing([trace(user:d(_), [exit,fail]), trace(user:p(_), [call])])]]]).
law(( tells(trace(p, call), A), tells(notraceall, _) ), A, [[trace(user:p(_), [call])]]).
law(tells(trace(no_such/2), A), A, [[existence_error(procedure, no_such/2)]]).
law(tells(trace(p/1, _), A), A, [[instantiation_error]]).
law(tells(trace(twice(1,_), call), A), A, [[domain_error(most_general_term, twice(1,_))]]).
law(( tells(trace(lists:append/3, call), _), append([1], [2], L), tells(notraceall, _) ), L, [[1,2]]).

% Spy points
law(( tells(spy(p/1), A), tells(spy(p/1), B), tells(nospy(p/1), C), tells(nospy(p/1), D), nodebug ), [A,B,C,D],
    [[[spy(user:p(_))], [already_spying(user:p(_))], [nospy(user:p(_))], []]]).
law(( tells(spy([q/1,d/1]), A), tells(debugging, B), tells(nospyall, C), nodebug, tells(debugging, D) ), [A,B,C,D],
    [[[spy(user:q(_)), spy(user:d(_))], [debugging(true, []), spying([user:d(_), user:q(_)]), trapping([])],
      [nospy(user:d(_)), nospy(user:q(_))], [debugging(false, []), trapping([])]]]).
law(( tells(spy(lists:append/3), A), tells(spy(atom_length/2), B), tells(nospyall, _), nodebug ), A-B,
    [[spy(lists:append(_,_,_))]-[spy(system:atom_length(_,_))]]).
law(tells(spy(no_such/3), A), A, [[existence_error(procedure, no_such/3)]]).
law(tells(spy(_), A), A, [[instantiation_error]]).

% Traps
law(( tells(trap(wanted(_)), A), tells(debugging, B), tells(notrap(wanted(1)), C), tells(notrap(other), D), nodebug ), [A,B,C,D],
    [[[trap(error(wanted(_), _))], [debugging(true, []), spying([]), trapping([error(wanted(_), _)])],
      [notrap([error(wanted(1), _)])], [notrap([])]]]).
raise(Formal) :- throw(error(Formal, x)), true.
law(( retractall(stopped(_)), tells(trap(wanted(_)), _), catch(raise(unwanted), _, true),
      findall(S, stopped(S), A), debug, catch(raise(wanted(1)), E, true), nodebug, tells(notrap(_), _),
      retract(stopped(exception-_)) ), A-E, [[]-error(wanted(1), x)]).

:- initialization(( check_laws(trace_points), halt )).
