% Messages that a program prints only while their topic is on, and assertions.
:- use_module(laws).
:- use_module(library(debug)).
:- multifile user:message_hook/3, prolog:debug_print_hook/3, prolog:assertion_failed/2.
:- dynamic seen/1, watched/0.
:- discontiguous law/3.

user:message_hook(Term, Kind, _) :- watched, Kind \== silent, assertz(seen(Kind-Term)).
prolog:debug_print_hook(Topic, Format, Arguments) :- watched, assertz(seen(debug(Topic, Format, Arguments))).
prolog:assertion_failed(_, Goal) :- watched, throw(failed(Goal)).

% The outcome of a goal, and what it wants to print.
shown(Goal, R, Seen) :-
    retractall(seen(_)),
    setup_call_cleanup(assertz(watched),
                       catch(( Goal -> R = yes ; R = no ), Ball, ( Ball = error(E, _) -> R = E ; R = Ball )),
                       retractall(watched)),
    findall(T, retract(seen(T)), Seen).
% What a goal writes to the error stream.
written(Goal, Text) :-
    tmp_file_stream(File, New, [encoding(utf8)]),
    stream_property(Old, alias(user_error)),
    set_stream(New, alias(user_error)),
    call_cleanup(ignore(Goal), ( set_stream(Old, alias(user_error)), close(New) )),
    read_file_to_string(File, Text, []), delete_file(File).

plain(X) :- debug(plain, "plain ~w", [X]).
deep(X) :- debug(deep(x), "deep ~w", [X]).
any(T, X) :- debug(T, "any ~w", [X]).

law(shown(plain(1), R, L), R-L, [yes-[]]).
law(( shown(debug(plain), R, L), shown(plain(2), R1, L1), shown(nodebug(plain), R2, L2),
     shown(plain(3), R3, L3) ), [R-L, R1-L1, R2-L2, R3-L3],
    [[yes-[], yes-[debug(plain, "plain ~w", user:[2])], yes-[], yes-[]]]).
law(( debug(plain), once(debugging(plain, V)), nodebug(plain), once(debugging(plain, W)) ), V-W,
    [true-false]).
law(( debug(plain), ( debugging(plain) -> A = on ; A = off ), nodebug(plain),
     ( debugging(plain) -> B = on ; B = off ) ), A-B, [on-off]).
law(( once(debugging(never_heard_of, _)) -> true ; fail ), x, []).
% A topic can be a term, and a term with variables switches everything that it matches.
law(( shown(debug(deep(_)), R, L), shown(deep(1), R1, L1), nodebug(deep(_)),
     shown(deep(2), R2, L2) ), [R-L, R1-L1, R2-L2],
    [[yes-[], yes-[debug(deep(x), "deep ~w", user:[1])], yes-[]]]).
law(( shown(debug(deep(y)), _, W), shown(deep(1), _, L), nodebug(deep(y)) ), W-L,
    [[warning-debug_no_topic(deep(y))]-[]]).
law(( debug(deep(x)), debug(plain), nodebug(_), shown(( deep(1), plain(1) ), _, L) ), L, [[]]).
law(( debug(_), shown(( deep(1), plain(1) ), _, L), nodebug(_) ), L,
    [[debug(deep(x), "deep ~w", user:[1]), debug(plain, "plain ~w", user:[1])]]).
% Whoever switches on what no program asks for is told once.
law(( shown(debug(nobody_asks_for_this), _, L), shown(debug(nobody_asks_for_this), _, M) ), L-M,
    [[warning-debug_no_topic(nobody_asks_for_this)]-[]]).
law(( shown(any(first_asked_for, 1), _, L), shown(debug(first_asked_for), _, M),
     shown(any(first_asked_for, 2), _, N), nodebug(first_asked_for) ), [L, M, N],
    [[[], [warning-debug_no_topic(first_asked_for)], [debug(first_asked_for, "any ~w", user:[2])]]]).
law(( shown(nodebug(never_on), R, L) ), R-L, [yes-[warning-debug_no_topic(never_on)]]).
law(( shown(debug([plain, deep(x)]), R, L), shown(plain(1), _, M),
     nodebug([plain, deep(x)]) ), [R-L, M], [[yes-[warning-debug_no_topic([plain, deep(x)])], []]]).
law(( member(G, [debug(1), debug("x"), debug(_, "a", []), nodebug(1), nodebug("x"),
     debugging(_, true)]), shown(G, R, L) ), G-R-L,
    [debug(1)-yes-[warning-debug_no_topic(1)], debug("x")-yes-[warning-debug_no_topic("x")],
     debug(nobody_asks_for_this, "a", [])-yes-[debug(nobody_asks_for_this, "a", user:[])],
     nodebug(1)-yes-[], nodebug("x")-yes-[], debugging(nobody_asks_for_this, true)-yes-[]]).
law(( debug(plain), member(G, [debug(plain, "~w", [1]), debug(plain, one, []), debug(plain, "~w", one),
     debug(plain, _, []), debug(plain, "~w", _)]), shown(G, R, L) ), G-R-L,
    [debug(plain, "~w", [1])-yes-[debug(plain, "~w", user:[1])],
     debug(plain, one, [])-yes-[debug(plain, one, user:[])],
     debug(plain, "~w", one)-yes-[debug(plain, "~w", user:one)],
     debug(plain, _, [])-yes-[debug(plain, _, user:[])],
     debug(plain, "~w", _)-yes-[debug(plain, "~w", user:_)]]).
law(nodebug(_), x, [x]).

% Where the messages go.
law(( debug(plain), written(plain(1), T), nodebug(plain), sub_string(T, B, 8, 0, E),
     sub_string(T, 0, 2, _, P), B > 0 ), P-E, ["% "-"plain 1\n"]).
law(( tmp_file_stream(F, S, []), debug(plain > S), written(plain(1), W), close(S), nodebug(plain),
     read_file_to_string(F, T, []), delete_file(F), sub_string(T, _, 8, 0, E) ), W-E, [""-"plain 1\n"]).
law(( debug(plain > user_error), written(plain(1), T), nodebug(plain), sub_string(T, _, 8, 0, E) ), E,
    ["plain 1\n"]).

% What an assertion does with its goal.
law(assertion(true), x, [x]).
law(assertion(member(X, [1, 2])), X, [_]).
law(assertion(X = 1), X, [_]).
law(( member(G, [fail, 1, (true, fail), member(3, [1, 2]), lists:append([a], [], [b])]),
     shown(assertion(G), R, _) ), G-R,
    [fail-failed(user:fail), 1-failed(user:1), (true, fail)-failed(user:(true, fail)),
     member(3, [1, 2])-failed(user:member(3, [1, 2])),
     (lists:append([a], [], [b]))-failed(lists:append([a], [], [b]))]).

:- initialization(( check_laws(debug_topics), halt )).
