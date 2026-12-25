% with_output_to/3: what a goal writes for the user is caught too.
:- use_module(laws).
:- discontiguous law/3.

all :- write(a), write(user_output, b), write(user_error, c), write(d).
% What Goal writes past the catch.
outside(Goal, Text) :- with_output_to(string(Text), Goal, [capture([user_output, user_error])]).

law(with_output_to(string(S), all, [capture([user_output, user_error])]), S, ["abcd"]).
law(outside(with_output_to(string(S), all, [capture([user_output])]), T), S-T, ["abd"-"c"]).
law(outside(with_output_to(string(S), all, [capture([user_error])]), T), S-T, ["acd"-"b"]).
law(outside(with_output_to(string(S), all, []), T), S-T, ["ad"-"bc"]).
law(outside(with_output_to(string(S), all), T), S-T, ["ad"-"bc"]).
law(outside(with_output_to(string(S), all, [capture([]), nosuch(1)]), T), S-T, ["ad"-"bc"]).
law(with_output_to(atom(S), all, [capture([user_output, user_error])]), S, [abcd]).
law(with_output_to(codes(S, T), write(user_output, a), [capture([user_output])]), S-T, [[97|Ax]-Ax]).
law(with_output_to(chars(S), write(user_output, ab), [capture([user_output])]), S, [[a, b]]).
law((with_output_to(string(S), print_message(error, format("a~w", [b])), [capture([user_error])]), sub_string(S, _, 3, 0, E)), E, ["ab\n"]).
law(with_output_to(string(S), member(X, [1, 2]), [capture([user_output])]), S-X, [""-1]).
law(with_output_to(string(_), fail, [capture([user_output])]), x, []).
law(with_output_to(string("ab"), all, [capture([user_output])]), x, []).

% The streams of the user are what they were, however it ends.
law(outside(( ignore(with_output_to(string(_), ( all, fail ), [capture([user_output, user_error])])), all ), T), T, ["abcd"]).
law(outside(( catch(with_output_to(string(_), ( all, throw(x) ), [capture([user_output, user_error])]), _, true), all ), T), T, ["abcd"]).
law(outside(( with_output_to(string(_), all, [capture([user_output, user_error])]), all ), T), T, ["abcd"]).

% With color(true) the output is a terminal.
terminal(T) :- current_output(S), ( stream_property(S, tty(T)) -> true ; T = false ).
law(with_output_to(string(_), terminal(T), [color(true)]), T, [true]).
law(with_output_to(string(_), terminal(T), [color(false)]), T, [false]).
law(with_output_to(string(_), terminal(T), [capture([user_output]), color(true)]), T, [true]).
law(with_output_to(string(_), terminal(T), []), T, [false]).

% Errors.
law(with_output_to(string(_), all, [capture(user_error)]), x, raises(type_error(list(oneof([user_output, user_error])), user_error))).
law(with_output_to(string(_), all, [capture([user_input])]), x, raises(type_error(oneof([user_output, user_error]), user_input))).
law(with_output_to(string(_), all, [capture(_)]), x, raises(instantiation_error)).
law(with_output_to(string(_), all, [capture([_])]), x, raises(instantiation_error)).
law(with_output_to(foo(_), all, [capture([user_output])]), x, raises(type_error(output, foo(_)))).
law(with_output_to(_, all, [capture([user_output])]), x, raises(instantiation_error)).
law(with_output_to(string(_), throw(x), [capture([user_output])]), x, throws(x)).


:- initialization(( check_laws(caught), halt )).
