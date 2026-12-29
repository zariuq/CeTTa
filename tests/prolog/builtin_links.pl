% The entry selected by a direct body goal stays linked even on
% failure. Compiling a branch and calling through call/1 are distinct
% from actually reaching that body goal. Keep these cases in order.
:- use_module(laws).
:- discontiguous law/3.

test_kind(X,n) :- number(X), !.
test_kind(X,l) :- is_list(X), !.
test_kind(_,s) :- !.
direct_list(X) :- is_list(X).
called_list(X) :- call(is_list(X)).
through_list(X) :- G=is_list(X), call(G).
direct_string(X) :- string(X).
direct_between(X) :- between(1,3,X).
direct_code(X) :- code_type(X,digit).
use_time :- catch(get_time(_),_,fail).

law((test_kind(3,T),T==n,called_list([]),through_list([]),assertz(is_list(user))),
    allowed,[allowed]).
law((direct_list(user),\+direct_list([]),abolish(is_list/1)),local,[local]).
law(direct_list([]),unexpected,raises(existence_error(procedure,is_list/1))).
law(called_list([]),yes,[yes]).
law(through_list([]),yes,[yes]).
law((assertz(is_list(second)),direct_list(second)),yes,[yes]).
law((direct_string("a"),assertz(string(ours))),allowed,[allowed]).
law((direct_between(2),assertz(between(a,b,c))),unexpected,
    raises(permission_error(modify,static_procedure,between/3))).
law(retractall(between(_,_,_)),unexpected,
    raises(permission_error(modify,static_procedure,between/3))).
law(dynamic(between/3),unexpected,
    raises(permission_error(redefine,built_in_procedure,between/3))).
law((abolish(between/3),assertz(between(a,b,c)),between(a,b,C)),C,[c]).
law((\+direct_code(97),assertz(code_type(changed,digit))),unexpected,
    raises(permission_error(modify,static_procedure,code_type/2))).
law((redefine_system_predicate(code_type(_,_)),assertz(code_type(changed,digit)),
     direct_code(changed),\+direct_code(49)),ok,[ok]).
law((use_time,assertz(get_time(ours))),ok,[ok]).

:- initialization((check_laws(builtin_links),halt)).
