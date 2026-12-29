% A direct final call can inherit the caller's check. Each exit
% reports the same owner, including after relocation or a retry.
:- use_module(laws).
:- use_module(library(lists)).
:- det((direct/1, exposed/1, indirect/1, pinned/1, nested/1, paired/1)).
:- discontiguous law/3.

row(1).
row(2).
row(2).
next(X) :- row(X).
direct(X) :- next(X).
exposed(X) :- next(X), true.
indirect(X) :- call(next(X)).
pinned(X) :- (true ; fail), next(X).
nested(X) :- direct(X).
paired(X) :- direct(X), true.

guarded(X) :- $, next(X).
resolved(X) :- $, user:next(X).
relocated(X) :- $, garbage_collect, next(X).
guard_meta(X) :- $, call(next(X)).
guard_prefix(X) :- $, next(X), true.
guard_left(X) :- $, (row(X) ; fail).
guard_right(X) :- $, (fail ; row(X)).
guard_join(X) :- $, (true ; fail), row(X).
guard_test(X) :- $, (true -> next(X) ; fail).
guard_builtin(X) :- $, between(1,2,X).
guard_control :- $, fail.
guard_false :- $, false.
guard_list(X) :- $, member(X,[1,2]).
guard_eq(X) :- $, X=2.
guard_literal :- $, 1=2.
guard_test_slot(X) :- $, integer(X).
guard_test_value :- $, integer(foo).
guard_cmp(X) :- $, X > 0.
guard_own(X) :- $, direct(X).
guard_retry(X) :- $, row(X), false.

report(G,Answer) :-
    catch((call(G) -> Answer=ok ; Answer=failed),
          error(determinism_error(Owner,det,Found,Why),_),
          Answer=at(Owner,Found,Why)).
with_flag(Flag,Setting,G,Answer) :-
    current_prolog_flag(Flag,Old),
    setup_call_cleanup(set_prolog_flag(Flag,Setting),report(G,Answer),set_prolog_flag(Flag,Old)).

law(report(direct(2),A),A,[at(row/1,nondet,property)]).
law(report(direct(3),A),A,[at(row/1,fail,property)]).
law(report(direct(1),A),A,[ok]).
law(report(exposed(2),A),A,[at(exposed/1,nondet,property)]).
law(report(indirect(2),A),A,[at(indirect/1,nondet,property)]).
law(report(pinned(2),A),A,[at(pinned/1,nondet,property)]).
law(report(nested(2),A),A,[at(row/1,nondet,property)]).
law(report(paired(2),A),A,[at(paired/1,nondet,property)]).
law(report(guarded(2),A),A,[at(row/1,nondet,guard_in_caller)]).
law(report(guarded(3),A),A,[at(row/1,fail,guard_in_caller)]).
law(report(resolved(2),A),A,[at(row/1,nondet,guard_in_caller)]).
law(report(relocated(2),A),A,[at(row/1,nondet,guard_in_caller)]).
law(report(guard_meta(2),A),A,[at(guard_meta/1,nondet,guard)]).
law(report(guard_prefix(2),A),A,[at(guard_prefix/1,nondet,guard)]).
law(report(guard_left(2),A),A,[at(guard_left/1,nondet,guard)]).
law(report(guard_right(2),A),A,[at(row/1,nondet,guard_in_caller)]).
law(report(guard_join(2),A),A,[at(guard_join/1,nondet,guard_in_caller)]).
law(report(guard_test(2),A),A,[at(row/1,nondet,guard_in_caller)]).
law(report(guard_builtin(_),A),A,[at(between/3,nondet,guard_in_caller)]).
law(report(guard_builtin(4),A),A,[at(between/3,fail,guard_in_caller)]).
law(report(guard_control,A),A,[at(guard_control/0,fail,guard)]).
law(report(guard_false,A),A,[at(false/0,fail,guard_in_caller)]).
law(report(guard_list(4),A),A,[at(lists:member_/3,fail,guard_in_caller)]).
law(report(guard_eq(1),A),A,[at(guard_eq/1,fail,guard)]).
law(report(guard_literal,A),A,[at((=)/2,fail,guard_in_caller)]).
law(report(guard_test_slot(foo),A),A,[at(guard_test_slot/1,fail,guard)]).
law(report(guard_test_value,A),A,[at(integer/1,fail,guard_in_caller)]).
law(report(guard_cmp(0),A),A,[at((>)/2,fail,guard_in_caller)]).
law(report(guard_own(2),A),A,[at(row/1,nondet,guard_in_caller)]).
law(report(guard_retry(2),A),A,[at(guard_retry/1,fail,guard_in_caller)]).
law(with_flag(debug,true,direct(2),A),A,[at(direct/1,nondet,property)]).
law(with_flag(debug,true,nested(2),A),A,[at(direct/1,nondet,property)]).
law(with_flag(debug,true,guarded(3),A),A,[at(guarded/1,fail,guard_in_caller)]).
law(with_flag(debug,true,guard_own(2),A),A,[at(guard_own/1,nondet,guard_in_caller)]).
law(with_flag(last_call_optimisation,false,direct(3),A),A,[at(direct/1,fail,property)]).
law(with_flag(last_call_optimisation,false,guarded(2),A),A,[at(guarded/1,nondet,guard_in_caller)]).
law(report(direct(3),A),A,[at(row/1,fail,property)]).

:- initialization((check_laws(tail_determinism),halt)).
