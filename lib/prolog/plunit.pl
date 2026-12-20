:- module(plunit, [run_tests/0, run_tests/1, assertion/1, set_test_options/1]).
:- meta_predicate assertion(0).
:- multifile unit_module/2.

% The native loader keeps each unit's declarations in its own module.
% Both test spellings are ordinary test/2 clauses in declaration order.
assertion(Goal) :-
    ( \+ \+ call(Goal) -> true ; throw(error(assertion_failed(Goal), assertion/1)) ).

set_test_options([]).
set_test_options([load(always)|Rest]) :- !, set_test_options(Rest).
set_test_options([Option|_]) :- throw(error(domain_error(test_option,Option), set_test_options/1)).

run_tests :- findall(U, unit_module(U,_), Units), run_tests(Units).
run_tests(Spec) :-
    findall(case(U,Name,M,Options,Body),
        ( select_unit(Spec,U,Pattern), unit_module(U,M),
          clause(M:test(Name,Options),Body), selected(Pattern,Name) ), Cases),
    ( Cases = [] -> throw(error(existence_error(test,Spec),run_tests/1)) ; true ),
    run_cases(Cases, 0, 0).

select_unit([H|T], U, P) :- !, (select_unit(H,U,P) ; select_unit(T,U,P)).
select_unit([], _, _) :- !, fail.
select_unit(U:P, U, some(P)) :- !.
select_unit(U, U, all).
selected(all, _).
selected(some(P), Name) :-
    ( is_list(P) -> lists:memberchk(Name,P) ; P = Name ).

run_cases([], Pass, Fail) :-
    format('~d passed, ~d failed~n', [Pass,Fail]), Fail =:= 0.
run_cases([case(U,N,M,Opt,Body)|Cases], Pass, Fail) :-
    catch(( run_case(M,Opt,Body) -> Result = ok ; Result = failed ), E, Result = error(E)),
    ( Result == ok -> P is Pass+1, F = Fail
    ; format('FAILED ~w:~w ~q~n', [U,N,Result]), P = Pass, F is Fail+1 ),
    run_cases(Cases,P,F).

run_case(M, Options, Body) :-
    ( is_list(Options) -> Modes = Options ; Modes = [Options] ),
    options(Modes, true, true, success, Setup, Cleanup, Expect),
    setup_call_cleanup(call(M:Setup), check(Expect,M,Body), call(M:Cleanup)).

options([], S,C,E, S,C,E).
options([setup(G)|T], _,C,E, A,B,D) :- !, options(T,G,C,E,A,B,D).
options([cleanup(G)|T], S,_,E, A,B,D) :- !, options(T,S,G,E,A,B,D).
options([nondet|T], S,C,E, A,B,D) :- !, options(T,S,C,E,A,B,D).
options([X|T], S,C,success, A,B,D) :- !, expectation(X,E), options(T,S,C,E,A,B,D).
options([X|_], _,_,_, _,_,_) :- throw(error(domain_error(test_option,X), run_tests/1)).
expectation(fail, failure) :- !.
expectation(throws(E), throws(E)) :- !.
expectation(true(Test), post(Test)) :- !.
expectation(X, post(X)) :-
    compound(X), functor(X,Op,2), lists:memberchk(Op, [==,\==,=@=,=:=]), !.
expectation(X, _) :- throw(error(domain_error(test_option,X),run_tests/1)).

check(success, M, Body) :- once(call(M:Body)).
check(failure, M, Body) :- \+ call(M:Body).
check(throws(E), M, Body) :- catch((once(call(M:Body)),fail), E, true).
check(post(Test), M, Body) :- once(call(M:Body)), call(M:Test).
