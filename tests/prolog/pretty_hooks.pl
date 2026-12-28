% Printed occurrences run their hooks once, including while fitting a
% line. SWI 10.1.21 and 11.1.2 replay the hooks during measurement.
:- use_module(laws).
:- use_module(library(pprint)).
:- use_module(library(lists)).
:- dynamic seen/1.
:- multifile user:portray/1.

user:portray(mark(X)) :- assertz(seen(X)),format('<~w>',[X]).
user:portray(decline(X)) :- assertz(seen(X)),fail.
user:portray(stop(X)) :- assertz(seen(X)),write('!'),throw(ended).
custom(mark(X),_) :- assertz(seen(custom(X))),format('{~w}',[X]).

capture(T,Options,S,L,E) :-
    retractall(seen(_)),
    with_output_to(string(S),
      ( current_output(Out),
        catch((print_term(T,[output(Out),tab_width(0)|Options]),E=done),E,true) )),
    findall(X,seen(X),L).

law((member(M,[80,5]),capture(f(mark(abc),mark(x)),[right_margin(M)],S,L,done)),S-L,
    ["f(<abc>,<x>)"-[abc,x],"f(<abc>,\n  <x>)"-[abc,x]]).
law(capture(pair(mark(a),mark(a)),[indent_arguments(2)],S,L,done),S-L,
    ["pair(\n  <a>,\n  <a>)"-[a,a]]).
law(capture(f(decline(a),mark(b)),[right_margin(6)],S,L,done),S-L,
    ["f(decline(a),\n  <b>)"-[a,b]]).
law(capture(f(mark(a),stop(b),mark(c)),[],S,L,E),S-L-E,["f(<a>,!"-[a,b]-ended]).
law(capture(f(mark(a),mark(b)),[write_options([portray(false)])],S,L,done),S-L,
    ["f(mark(a),mark(b))"-[]]).
law(capture(mark(a),[write_options([portray_goal(user:custom)])],S,L,done),S-L,
    ["{a}"-[custom(a)]]).
law(capture('$portrayed'("raw"),[],S,L,done),S-L,["'$portrayed'(\"raw\")"-[]]).
law((dif(X,no),capture(pair(X,X),[],S,L,done),var(X),\+ X=no),S-L,
    ["pair(A,A), % with constraints\n    dif(A,no)"-[]]).
:- initialization((check_laws(pretty_hooks),halt)).
