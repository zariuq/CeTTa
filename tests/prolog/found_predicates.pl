% The predicates that a specification means, as '$find_predicate'/2 finds them.
:- use_module(laws).
:- discontiguous law/3.
:- multifile user:message_hook/3.
:- dynamic([user:message_hook/3, asked/1]).

my_pred(1).
my_pred(1, 2).
:- dynamic dyn_one/1.
names_a:there_one(1).
names_b:there_one(1).
names_b:my_pred(1).
names_b:'$there_too'(1).

% With the module in which they are defined.
law('$find_predicate'(my_pred, L), L, [[names_b:my_pred/1, user:my_pred/1, user:my_pred/2]]).
law('$find_predicate'(my_pred/1, L), L, [[names_b:my_pred/1, user:my_pred/1]]).
law('$find_predicate'(my_pred/2, L), L, [[user:my_pred/2]]).
law('$find_predicate'(my_pred//0, L), L, [[user:my_pred/2]]).
law('$find_predicate'(my_pred(_, _), L), L, [[user:my_pred/2]]).
law('$find_predicate'(my_pred(1), L), L, [[names_b:my_pred/1, user:my_pred/1]]).
law('$find_predicate'(my_pred/_, L), L, [[names_b:my_pred/1, user:my_pred/1, user:my_pred/2]]).
law('$find_predicate'(user:my_pred, L), L, [[names_b:my_pred/1, user:my_pred/1, user:my_pred/2]]).
law('$find_predicate'(_:my_pred/1, L), L, [[names_b:my_pred/1, user:my_pred/1]]).
law('$find_predicate'(names_b:my_pred, L), L, [[names_b:my_pred/1]]).
law('$find_predicate'(names_b:my_pred(_), L), L, [[names_b:my_pred/1]]).
law('$find_predicate'(names_a:names_b:my_pred, L), L, [[names_b:my_pred/1]]).
law('$find_predicate'(names_b:_/1, L), L, [[names_b:'$there_too'/1, names_b:my_pred/1, names_b:there_one/1]]).
law('$find_predicate'(dyn_one, L), L, [[user:dyn_one/1]]).
law('$find_predicate'(there_one, L), L, [[names_a:there_one/1, names_b:there_one/1]]).
law('$find_predicate'(atom_length, L), L, [[system:atom_length/2]]).
law('$find_predicate'(call/3, L), L, [[system:call/3]]).
law('$find_predicate'(',', L), L, [[system:(',')/2]]).
law('$find_predicate'([_|_], L), L, [[system:'[|]'/2]]).
law('$find_predicate'(my_pred/1, [_|_]), x, [x]).
law('$find_predicate'(my_pred/1, []), x, []).
% From a library that is not loaded: no module yet.
law('$find_predicate'(top_sort, L), L, [[top_sort/2]]).
law('$find_predicate'(names_a:top_sort/2, L), L, [[top_sort/2]]).
law('$find_predicate'(add_to_heap(_, _, _, _), L), L, [[add_to_heap/4]]).
law('$find_predicate'(names_a:top_sort/3, _), x, raises(existence_error(procedure, names_a:top_sort/3))).
law('$find_predicate'(names_a:atom_length/2, _), x, raises(existence_error(procedure, names_a:atom_length/2))).
law('$find_predicate'(xyzzy, _), x, raises(existence_error(procedure, xyzzy))).
law('$find_predicate'(user:xyzzy/1, _), x, raises(existence_error(procedure, xyzzy/1))).
law('$find_predicate'(names_a:xyzzy(1), _), x, raises(existence_error(procedure, names_a:xyzzy(1)))).
law('$find_predicate'("my_pred"/1, _), x, raises(existence_error(procedure, "my_pred"/1))).
law('$find_predicate'(1/1, _), x, raises(existence_error(procedure, 1/1))).
law('$find_predicate'(1, _), x, raises(type_error(predicate_indicator, 1))).
law('$find_predicate'("my_pred", _), x, raises(type_error(predicate_indicator, "my_pred"))).
law('$find_predicate'([], _), x, raises(type_error(predicate_indicator, []))).

% A name that differs by a slip only: whether it is meant is asked.
horse(1).
horse(1, 2).
user:message_hook(dwim_correct(Text), query, _) :- assertz(asked(Text)).
with_keys(Text, Goal) :-
    setup_call_cleanup(
        ( open_string(Text, S), stream_property(Old, alias(user_input)), set_stream(S, alias(user_input)) ),
        Goal,
        ( set_stream(Old, alias(user_input)), close(S) )).
law((with_keys("y", '$find_predicate'(horze, [_, _])), findall(A, retract(asked(A)), L)), L, [[horse]]).
law((with_keys("n", catch('$find_predicate'(horze, _), error(E, _), true)), findall(A, retract(asked(A)), L)),
    E-L, [existence_error(procedure, horze)-[horse]]).
law((catch('$find_predicate'(horze/4, _), error(E, _), true), findall(A, retract(asked(A)), L)),
    E-L, [existence_error(procedure, horze/4)-[]]).

:- initialization(( check_laws(found_predicates), halt )).
