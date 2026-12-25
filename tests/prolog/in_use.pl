% The functors that are in use, the keys of flag/3, and a Prolog flag that is
% taken back.
:- use_module(laws).
:- discontiguous law/3.

my_functor(1, 2).
my_clause :- my_functor(only_here(1, 2, 3), _).

law(current_functor(my_functor, A), A, [2]).
law(current_functor(my_functor, 2), x, [x]).
law(current_functor(my_functor, 7), x, []).
law(current_functor(my_functor, 0), x, []).
law(current_functor(my_clause, A), A, [0]).
law(current_functor(only_here, A), A, [3]).
law((X = just_made(1, 2), current_functor(just_made, 2)), X, [just_made(1, 2)]).
law(once((current_functor(N, 2), N == my_functor)), N, [my_functor]).
law((current_functor(atom_length, A)), A, [2]).
law(current_functor('[|]', A), A, [2]).
law((atom_concat(no_such_, functor, N), current_functor(N, _)), x, []).
law(current_functor(my_functor, -1), x, []).
law((member(N, [1, "a", f(x), []]), catch(current_functor(N, _), error(E, _), true)), E,
    [type_error(atom, 1), type_error(atom, "a"), type_error(atom, f(x)), type_error(atom, [])]).
law((member(A, [a, 1.0]), catch(current_functor(_, A), error(E, _), true)), E,
    [type_error(integer, a), type_error(integer, 1.0)]).

law((flag(in_use_a, _, 3), flag(in_use_b, _, 1.5), flag(in_use(1, 2), _, 1), flag(77, _, 1),
     setof(K, ( current_flag(K), memberchk(K, [in_use_a, in_use_b, 77, in_use(x, y), other]) ), L)), L,
    [[77, in_use_a, in_use_b, in_use(x, y)]]).
law((flag(in_use_a, _, 3), current_flag(in_use_a)), x, [x]).
law((get_flag(in_use_c, _), current_flag(in_use_c)), x, [x]).
law((flag(in_use(1, 2), _, 1), current_flag(in_use(X, Y))), X-Y, [_-_]).
law((flag(in_use(1, 2), _, 1), current_flag(in_use(3, 4))), x, [x]).
law((member(K, [no_such_flag, 78, in_use(_), []]), current_flag(K)), K, []).
law((member(K, ["a", 1.5]), catch(current_flag(K), error(E, _), true)), E, [type_error(key, "a"), type_error(key, 1.5)]).

law((push_prolog_flag(in_use_flag, 1), current_prolog_flag(in_use_flag, V), pop_prolog_flag(in_use_flag),
     \+ current_prolog_flag(in_use_flag, _)), V, [1]).

:- initialization(( check_laws(in_use), halt )).
