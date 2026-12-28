/* The call of one terminal or one nonterminal through phrase/2,3 or call_dcg/3
 * as the goal it stands for, for a program that expands its goals. */
:- module(apply_macros, [expand_phrase/2, expand_phrase/4, apply_macros_sentinel/0]).
:- autoload(library(lists), [append/3]).
:- multifile system:goal_expansion/4.

% Seen where a program has loaded this library, and only there.
apply_macros_sentinel.

/* expand_phrase(+Goal0, ?Place0, -Goal, -Place): Place0 and Place are the
 * layouts of the goals, as subterm_positions/1 of read_term/2 has them. Bodies
 * with a control structure are left to phrase/2,3, and so the call fails. */
expand_phrase(Goal0, Goal) :- expand_phrase(Goal0, _, Goal, _).
expand_phrase(Goal0, Place0, Goal, Place) :-
    nonvar(Goal0), called(Goal0, Body, In, Out),
    first_part(Place0, BodyPlace),
    plain(Body, BodyPlace, In, Out, Goal, Place).

called(phrase(Body, In), Body, In, []).
called(phrase(Body, In, Out), Body, In, Out).
called(call_dcg(Body, In, Out), Body, In, Out).

first_part(Place, _) :- var(Place), !.
first_part(term_position(_, _, _, _, Parts), Part) :- ( var(Parts) -> true ; Parts = [Part|_] ).
first_part(parentheses_term_position(_, _, Inner), Part) :- first_part(Inner, Part).

plain(Body, _, _, _, _, _) :- var(Body), !, fail.
plain(Body, Place0, In, Out, In=List, Place) :-
    terminals(Body, Terminals), !,
    append(Terminals, Out, List),
    (   extent(Place0, From, To)
    ->  Place = term_position(From, To, From, To, [From-To,From-To])
    ;   true
    ).
plain(Module:Body, Place0, In, Out, Module:Goal, Place) :- !,
    parts(Place0, [PlaceM,PlaceB], [PlaceM,PlaceG], Place),
    plain(Body, PlaceB, In, Out, Goal, PlaceG).
plain(Body, Place0, In, Out, Goal, Place) :-
    callable(Body), \+ control(Body), \+ Body = [_|_], \+ is_dict(Body),
    Body =.. List0, append(List0, [In,Out], List), Goal =.. List,
    nonterminal_place(Place0, Place).

terminals(Body, Terminals) :-
    (   string(Body) -> string_codes(Body, Terminals)
    ;   is_list(Body), Terminals = Body
    ).

% The two arguments that are added have no text. They stand at the end.
nonterminal_place(Place, _) :- var(Place), !.
nonterminal_place(parentheses_term_position(From, To, Inner0),
                  parentheses_term_position(From, To, Inner)) :- !,
    nonterminal_place(Inner0, Inner).
nonterminal_place(Place0, Place) :-
    extent(Place0, _, End), parts(Place0, Parts0, Parts, Place),
    append(Parts0, [End-End,End-End], Parts).

control((_,_)).
control((_;_)).
control((_'|'_)).
control((_->_)).
control((_*->_)).
control(\+_).
control({_}).
control(!).

% In an optimised text a statically visible phrase can pass its two
% list arguments directly. A variable body and control goals still
% require the runtime grammar interpreter.
system:goal_expansion(Original,At,Expanded,Place) :-
    current_prolog_flag(optimise,true),
    apply_macros:expand_phrase(Original,At,Expanded,Place).

extent(Place, _, _) :- var(Place), !, fail.
extent(From-To, From, To).
extent(string_position(From, To), From, To).
extent(list_position(From, To, _, _), From, To).
extent(term_position(From, To, _, _, _), From, To).
extent(parentheses_term_position(From, To, _), From, To).

% The layout of a term whose parts have the layouts Parts instead of Parts0.
parts(Place, _, _, _) :- var(Place), !.
parts(From-To, [], Parts, term_position(From, To, From, To, Parts)).
parts(term_position(From, To, FromF, ToF, Parts0), Parts0, Parts,
      term_position(From, To, FromF, ToF, Parts)).
parts(parentheses_term_position(From, To, Inner0), Parts0, Parts,
      parentheses_term_position(From, To, Inner)) :-
    parts(Inner0, Parts0, Parts, Inner).
