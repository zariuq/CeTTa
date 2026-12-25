% Prolog flags that are set for a while.
:- use_module(laws).
:- discontiguous law/3.

:- create_prolog_flag(flags_own, 1, []).
:- create_prolog_flag(flags_fixed, 1, [access(read_only)]).

value(Flag, Value) :- current_prolog_flag(Flag, Value).

law((push_prolog_flag(occurs_check, true), value(occurs_check, V1), pop_prolog_flag(occurs_check), value(occurs_check, V2)),
    V1-V2, [true-false]).
law((push_prolog_flag(flags_own, 2), push_prolog_flag(flags_own, 3), value(flags_own, V1), pop_prolog_flag(flags_own),
     value(flags_own, V2), pop_prolog_flag(flags_own), value(flags_own, V3)), [V1,V2,V3], [[3,2,1]]).
law((push_prolog_flag(occurs_check, true), set_prolog_flag(occurs_check, error), pop_prolog_flag(occurs_check),
     value(occurs_check, V)), V, [false]).
law((push_prolog_flag(occurs_check, true), push_prolog_flag(flags_own, 5), pop_prolog_flag(occurs_check),
     value(flags_own, V1), pop_prolog_flag(flags_own), value(flags_own, V2)), V1-V2, [5-1]).
law((push_prolog_flag(occurs_check, true), ( X = f(X) -> R = yes ; R = no ), pop_prolog_flag(occurs_check)), R, [no]).
law(pop_prolog_flag(flags_own), x, raises(existence_error(pushed_flag, flags_own))).
law(push_prolog_flag(occurs_check, foo), x, raises(domain_error(occurs_check, foo))).
law((catch(push_prolog_flag(occurs_check, foo), _, true), pop_prolog_flag(occurs_check)), x,
    raises(existence_error(pushed_flag, occurs_check))).
law(push_prolog_flag(flags_fixed, 2), x, raises(permission_error(modify, flag, flags_fixed))).
law(push_prolog_flag(_, 2), x, raises(instantiation_error)).
law(push_prolog_flag(occurs_check, _), x, raises(instantiation_error)).
law(push_prolog_flag(1, 2), x, raises(type_error(atom, 1))).
law(pop_prolog_flag(_), x, raises(instantiation_error)).
law(pop_prolog_flag(1), x, raises(type_error(atom, 1))).

% In a file.
:- push_prolog_flag(double_quotes, atom).
as_atom("text").
:- pop_prolog_flag(double_quotes).
as_string("text").
law((as_atom(X), as_string(Y)), X-Y, [text-"text"]).

:- initialization(( check_laws(flags), halt )).
