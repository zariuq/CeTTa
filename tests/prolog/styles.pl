% The checks of style: which are on, for how long, and the warning of
% read_clause/3 about a variable that occurs once.
:- use_module(laws).
:- use_module(library(lists)).
:- discontiguous law/3.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3, said/1.
:- dynamic([on_during/2, on_later/2]).

on(On) :-
    findall(S, ( member(S, [singleton, discontiguous, charset, no_effect, var_branches]), style_check(?(S)) ), On).

% The style belongs to the file that sets it and to the files that it loads
% afterwards.
:- on(On), assertz(on_during(before, On)).
:- style_check(-singleton).
:- on(On), assertz(on_during(after, On)).
:- open_string(":- on(On), assertz(on_during(inner, On)).\n:- style_check(-no_effect).\n:- on(On), assertz(on_during(inner_after, On)).\n:- initialization((on(On), assertz(on_later(inner, On)))).\n", S),
   load_files(styles_inner, [stream(S)]), close(S).
:- on(On), assertz(on_during(again, On)).
:- initialization((on(On), assertz(on_later(outer, On)))).

law(on_during(before, L), L, [[singleton, discontiguous, no_effect]]).
law(on_during(after, L), L, [[discontiguous, no_effect]]).
law(on_during(inner, L), L, [[discontiguous, no_effect]]).
law(on_during(inner_after, L), L, [[discontiguous]]).
law(on_during(again, L), L, [[discontiguous, no_effect]]).
law(on_later(inner, L), L, [[discontiguous, no_effect]]).
law(on_later(outer, L), L, [[singleton, discontiguous, no_effect]]).
law(on(L), L, [[singleton, discontiguous, no_effect]]).

% Run a goal and put back what it changes.
trying(Goal) :-
    on(On),
    call_cleanup(once(Goal),
                 ( forall(member(S, [singleton, discontiguous, no_effect, var_branches, charset]), style_check(-S)),
                   forall(member(S, On), style_check(+S)) )).
law(trying(( style_check(-singleton), on(L) )), L, [[discontiguous, no_effect]]).
law(trying(( style_check(-singleton), style_check(-singleton), style_check(+singleton), on(L) )), L, [[singleton, discontiguous, no_effect]]).
law(trying(( style_check(+charset), style_check(+var_branches), on(L) )), L, [[singleton, discontiguous, charset, no_effect, var_branches]]).
law(trying(( once(style_check([-singleton, -discontiguous])), on(L) )), L, [[no_effect]]).
law(trying(style_check([])), x, [x]).
law(style_check(?(singleton)), x, [x]).
law(style_check(?(charset)), x, []).
law(style_check(?(nosuch)), x, []).
law(style_check(_), x, raises(instantiation_error)).
law(style_check(foo), x, raises(type_error('+|-|?(Flag)', foo))).
law(style_check(+foo), x, raises(domain_error(style_name, foo))).
law(style_check(-foo), x, raises(domain_error(style_name, foo))).
law(style_check([+singleton|_]), x, raises(instantiation_error)).

% The names of the variables that a warning is about.
warned(Text, Options, Names) :-
    retractall(said(_)),
    setup_call_cleanup(( asserta((user:message_hook(singletons(_, N), warning, _) :- assertz(said(N))), Ref),
                         open_string(Text, S) ),
                       read_clause(S, _, Options),
                       ( close(S), erase(Ref) )),
    findall(N, retract(said(N)), Names).
law(warned("a(X) :- b.", [], N), N, [[['X']]]).
law(warned("a(X, Y, X, Z) :- b.", [], N), N, [[['Y', 'Z']]]).
law(warned("a(X) :- b(X).", [], N), N, [[]]).
law(warned("a(_X, _Y, _Y, _, __, __z, _9).", [], N), N, [[]]).
law(warned("a(_x).", [], N), N, [[['_x']]]).
law(warned("a(X), _x, _Y, __z.", [var_prefix(true)], N), N, [[['_x']]]).
law(warned("a(X) :- \"X\", 'X'.", [], N), N, [[['X']]]).
law(warned("a(X).", [singletons(_)], N), N, [[['X']]]).
law(trying(( style_check(-singleton), warned("a(X) :- b.", [], N) )), N, [[]]).

:- initialization(( check_laws(styles), halt )).
