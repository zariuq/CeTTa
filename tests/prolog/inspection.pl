% The declaration concerns inspection of clauses, independently of
% whether a predicate is exported, public or callable.
:- use_module(laws).
:- '$clausable'(visible_code/0).
:- '$clausable'(law/3).
:- public named_code/0.
:- dynamic changing_code/0.
visible_code.
named_code.
changing_code.
ordinary_code.

law(clause(ordinary_code,true),ok,[ok]).
law(set_prolog_flag(protect_static_code,true),ok,[ok]).
law(current_prolog_flag(protect_static_code,true),ok,[ok]).
law((ordinary_code,named_code,visible_code),ok,[ok]).
law(clause(visible_code,true),ok,[ok]).
law(clause(changing_code,true),ok,[ok]).
law(clause(ordinary_code,_),ok,raises(permission_error(access,private_procedure,ordinary_code/0))).
law(clause(named_code,_),ok,raises(permission_error(access,private_procedure,named_code/0))).
law((nth_clause(ordinary_code,1,R),clause(_,_,R)),ok,
    raises(permission_error(access,private_procedure,ordinary_code/0))).
law(dynamic(ordinary_code/0),ok,raises(permission_error(modify,static_procedure,ordinary_code/0))).
law('$clausable'(ordinary_code/0),ok,raises(permission_error(modify,static_procedure,ordinary_code/0))).
law(set_prolog_flag(protect_static_code,false),ok,
    raises(permission_error(set,prolog_flag,protect_static_code))).

:- initialization((check_laws(inspection),halt)).
