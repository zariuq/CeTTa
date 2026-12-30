% Unit tests: what a test can expect, how often and in which order its parts
% run, what is held back, what a run gives, and what is printed about it.
:- use_module(laws).
:- use_module(library(plunit)).
:- use_module(library(lists)).
:- use_module(library(debug)).
:- use_module(library(filesex)).
:- use_module(library(readutil)).
:- discontiguous law/3.
:- multifile user:message_hook/3.
:- dynamic user:message_hook/3, listening/0, said/1, did/1, this_file/1.

:- prolog_load_context(source, File), assertz(this_file(File)).

% While a law listens, what the library prints is kept, with N for a time,
% HERE for a place in this file and three dots for a row of them.
user:message_hook(plunit(_), Kind, Lines) :-
    Kind \== silent, listening, !,
    with_output_to(string(Text), print_message_lines(current_output, '', Lines)),
    string_codes(Text, Codes),
    phrase(plain(Plain0), Codes),
    ( append(Plain, `\n`, Plain0) -> true ; Plain = Plain0 ),
    string_codes(Said, Plain),
    ( Said == "" -> true ; assertz(said(Kind-Said)) ).
user:message_hook(error(Error, _), error, _) :- listening, !, assertz(said(error-Error)).

plain(Out) --> { this_file(File), atom_codes(File, Name) }, Name, ":", digits([_|_]), !,
    { append(`HERE`, Rest, Out) }, plain(Rest).
plain(Out) --> digits([_|_]), ".", digits([_, _, _]), !, { append(`N`, Rest, Out) }, plain(Rest).
plain(Out) --> "...", dots, !, { append(`...`, Rest, Out) }, plain(Rest).
plain([C|Rest]) --> [C], !, plain(Rest).
plain([]) --> [].

digits([D|Ds]) --> [D], { code_type(D, digit) }, !, digits(Ds).
digits([]) --> [].
dots --> ".", !, dots.
dots --> [].

% said(Goal, Result, Said): Result is yes, no or the ball of Goal.
said(Goal, Result, Said) :-
    retractall(said(_)),
    setup_call_cleanup(asserta(listening, Ref), gives(Goal, Result), erase(Ref)),
    findall(S, said(S), Said).
gives(Goal, Result) :-
    catch(( call(Goal) -> Result = yes ; Result = no ), Ball, true),
    ( nonvar(Ball), Ball = error(Error, _) -> Result = Error ; nonvar(Ball) -> Result = Ball ; true ).

% How many of the tests have passed and failed.
result(Tests, Passed/Failed) :-
    said(run_tests(Tests, [summary(Summary)]), yes, _),
    get_dict(passed, Summary, Passed), get_dict(failed, Summary, Failed).
summary(Tests, Pairs) :-
    said(run_tests(Tests, [summary(Summary)]), yes, _),
    dict_pairs(Summary, _, Pairs).

note(X) :- assertz(did(X)).
done(Goal, Done) :- retractall(did(_)), said(Goal, _, _), findall(X, did(X), Done).

% The tests of this unit pass.
:- begin_tests(right).
test(succeeds) :- true.
test(first_answer, X == 1) :- member(X, [1, 2]), !.
test(same, X == f(Y)) :- X = f(Y).
test(as_numbers, X =:= 2) :- X = 2.0.
test(variant, X =@= f(_, _)) :- X = f(_, _).
test(unifies, X = f(_)) :- X = f(1).
test(either_side, 1 == X) :- X = 1.
test(any_goal, true(X > 1)) :- X = 2.
test(several, [true(X > 1), Y == b, true(true), true]) :- X = 2, Y = b.
test(fails, fail) :- fail.
test(fails_in_a_list, [fail]) :- member(_, []).
test(raises, error(type_error(integer, a))) :- sub_atom(abc, a, _, _, _).
test(raises_in_a_context, error(type_error(_, a), _)) :- sub_atom(abc, a, _, _, _).
test(throws, throws(ball(_))) :- throw(ball(1)).
test(exception, exception(ball)) :- throw(ball).
test(all, all(X == [1, 2, 3])) :- member(X, [1, 2, 3]).
test(all_of_none, all(X == [])) :- member(X, []).
test(all_of_two, all(X-Y == [1-a, 2-b])) :- member(X-Y, [1-a, 2-b]).
test(all_variant, all(X =@= [f(_), _])) :- member(X, [f(_), _]).
test(set, set(X == [a, b])) :- member(X, [b, a, b]).
test(set_in_any_order, set(X == [b, a, b])) :- member(X, [b, a]).
test(may_have_more, nondet) :- member(_, [1, 2]).
test(may_have_more_with_a_value, [nondet, X == 1]) :- member(X, [1, 2]).
test(cut_in_the_body) :- member(_, [1, 2]), !.
test(sees_the_module_around_it) :- outside(1).
test(helper_of_the_unit, X == inner) :- helper(X).
test(finite_trees, [occurs_check(true), fail]) :- X = f(X).
test(finite_trees_only, [occurs_check(error), error(occurs_check(_, _))]) :- X = f(X).
test(old_name_of_it, [sto(finite_trees), fail]) :- X = f(X).
test(infinite_trees, [sto(rational_trees)]) :- X = f(X).
helper(inner).
:- end_tests(right).
outside(1).

law(result(right, R), R, [30/0]).
law(said(run_tests(right), Result, Said), Result-First-Last, [yes-First-Last]) :-
    First = (informational-"Start unit: right"),
    said(run_tests(right), _, Said0), Said0 = [First|_], append(_, [Last], Said0),
    Said = [First|_].
law(catch(helper(_), error(E, _), true), E, [existence_error(procedure, helper/1)]).

% Those of this one do not.
:- begin_tests(wrong).
test(fails) :- fail.
test(throws) :- throw(oops).
test(raises) :- sub_atom(abc, a, _, _, _).
test(succeeds, fail) :- true.
test(no_error, error(_)) :- true.
test(fails_instead, error(_)) :- fail.
test(another_ball, throws(a(_))) :- throw(b).
test(not_an_instance, throws(f(a, X, X))) :- throw(f(_, _, _)).
test(value, X == f(Y, Y)) :- X = f(_, 'B').
test(plain_value, 1 == 2) :- true.
test(two_values, [X == 2, Y == 3, Z == 1]) :- X = 1, Y = 1, Z = 1.
test(goal, true(X > 1)) :- X = 1.
test(all, all(X == [1])) :- member(X, [1, 2]).
test(set, set(X == [1, 1])) :- member(X, [2, 1, 2]).
test(preparation, setup(fail)) :- true.
test(preparation_throws, setup(throw(x))) :- true.
test(output) :- format("some text~n"), format(user_error, "more~n", []), fail.
:- end_tests(wrong).

law(result(wrong, R), R, [0/17]).
failure(Name, Text) :-
    said(run_tests(wrong:Name), no, Said),
    memberchk(error-Text0, Said),
    atomics_to_string(['HERE:\n    test wrong:', Name, ': '], Before),
    string_concat(Before, Text, Text0).
law(failure(fails, T), T, ["failed"]).
law(failure(throws, T), T, ["throw(oops)"]).
law(failure(succeeds, T), T, ["succeeded"]).
law(failure(no_error, T), T, ["no_exception"]).
law(failure(fails_instead, T), T, ["failed"]).
law(failure(another_ball, T), T, ["wrong error\n    Expected: a(A)\n    Got:      b"]).
law(failure(not_an_instance, T), T, ["wrong error\n    Expected: f(a,A,A)\n    Got:      f(B,C,D)"]).
law(failure(value, T), T, ["\nwrong answer for X (compared using ==)\n    Expected: f(A,A)\n    Got:      f(B,'B')"]).
law(failure(plain_value, T), T, ["\nwrong answer (compared using ==)\n    Expected: 2\n    Got:      1"]).
law(failure(two_values, T), T, ["\nwrong answer for X (compared using ==)\n    Expected: 2\n    Got:      1\nwrong answer for Y (compared using ==)\n    Expected: 3\n    Got:      1"]).
law(failure(all, T), T, ["\nwrong \"all\" answer:\n    Expected: [1]\n       Found: [1,2]"]).
law(failure(set, T), T, ["\nwrong \"set\" answer:\n    Expected: [1]\n       Found: [1,2]"]).
law(failure(preparation, T), T, ["test setup goal failed"]).
law(failure(preparation_throws, T), T, ["test setup goal failed"]).
law(failure(output, T), T, ["failed\nsome text\nmore\n"]).
law(( failure(raises, T), sub_string(T, _, _, 0, "Type error: `integer' expected, found `a' (an atom)"), sub_string(T, 0, _, _, "received error: ") ), x, [x]).

% The place of a test is that of its clause.
law(( plunit:current_test(wrong, throws, Line, _, _), said(run_tests(wrong:throws), _, _), this_file(F),
      setup_call_cleanup(open(F, read, S), ( forall(between(2, Line, _), read_line_to_string(S, _)), read_line_to_string(S, Text) ), close(S)) ),
    Text, ["test(throws) :- throw(oops)."]).

% The parts of a unit and of its tests, one after the other. Everything that has
% to hold is looked at, also after something that does not.
:- begin_tests(parts, [setup(note(unit_setup)), cleanup(note(unit_cleanup)), condition(note(unit_condition))]).
test(a, [cleanup(note(cleanup(X))), setup(note(setup)), true(note(check1(X))), true(note(check2)), condition(note(condition))]) :- note(body), X = 1.
test(b, [setup(note(setup)), cleanup(note(cleanup))]) :- note(body), fail.
test(c, [cleanup(note(cleanup)), true(note(check1)), true((note(check2), fail)), true(note(check3))]) :- note(body).
test(d, [setup((note(setup), fail)), cleanup(note(cleanup))]) :- note(body).
test(e, [cleanup(note(cleanup)), throws(x)]) :- note(body), throw(x).
test(f, [setup(X = 1), cleanup(note(cleanup(X)))]) :- note(body(X)).
test(g, [setup(note(first)), setup(note(second)), cleanup(note(first)), cleanup(note(second))]) :- true.
:- end_tests(parts).
law(done(run_tests(parts:a), L), L, [[unit_condition, condition, unit_setup, setup, body, check1(1), check2, cleanup(1), unit_cleanup]]).
law(done(run_tests(parts:b), L), L, [[unit_condition, unit_setup, setup, body, cleanup, unit_cleanup]]).
law(done(run_tests(parts:c), L), L, [[unit_condition, unit_setup, body, check1, check2, check3, cleanup, unit_cleanup]]).
law(done(run_tests(parts:d), L), L, [[unit_condition, unit_setup, setup, unit_cleanup]]).
law(done(run_tests(parts:e), L), L, [[unit_condition, unit_setup, body, cleanup, unit_cleanup]]).
law(done(run_tests(parts:f), L), L, [[unit_condition, unit_setup, body(1), cleanup(1), unit_cleanup]]).
law(done(run_tests(parts:g), L), L, [[unit_condition, unit_setup, first, first, unit_cleanup]]).
law(result(parts, R), R, [4/3]).

% A clean-up that goes wrong does not change what the test has given.
:- begin_tests(cleaning).
test(fails, cleanup(fail)) :- true.
test(throws, cleanup(throw(oops))) :- true.
:- end_tests(cleaning).
law(result(cleaning, R), R, [2/0]).

% forall/1 repeats a test, and each solution counts.
:- begin_tests(repeated).
test(pairs, [forall(member(X-Y, [1-2, 2-3, 3-5])), Z == Y]) :- Z is X+1.
test(never, forall(fail)) :- fail.
test(with_the_rest, [forall(member(X, [1, 2])), setup(note(setup(X))), cleanup(note(cleanup(X)))]) :- note(body(X)).
:- end_tests(repeated).
law(result(repeated:pairs, R), R, [2/1]).
law(result(repeated:never, R), R, [0/0]).
law(done(run_tests(repeated:with_the_rest), L), L, [[setup(1), body(1), cleanup(1), setup(2), body(2), cleanup(2)]]).
law(( said(run_tests(repeated:pairs), no, Said), memberchk(error-T, Said) ), T,
    ["HERE:\n    test repeated:pairs (3-th forall generator = member(3-5,[1-2,2-3,3-5])): \nwrong answer for Z (compared using ==)\n    Expected: 5\n    Got:      4"]).

% Tests that are held back, and tests that are known to go wrong.
:- begin_tests(held).
test(blocked, blocked(later)) :- fail.
test(on_a_condition, condition(fail)) :- fail.
test(on_a_true_condition, condition(true)) :- true.
test(known, fixme(soon)) :- fail.
test(known_but_passes, fixme(soon)) :- true.
test(more_left) :- member(_, [1, 2]).
:- end_tests(held).
:- begin_tests(blocked, [blocked(why)]).
test(a) :- fail.
:- end_tests(blocked).
:- begin_tests(unwanted, [condition(fail)]).
test(a) :- fail.
:- end_tests(unwanted).
law(summary(held, S), S, [[blocked-1, failed-0, fixme-2, passed-2, timeout-0, total-4]]).
law(summary(blocked, S), S, [[blocked-0, failed-0, fixme-0, passed-0, timeout-0, total-0]]).
law(summary(unwanted, S), S, [[blocked-0, failed-0, fixme-0, passed-0, timeout-0, total-0]]).
law(said(run_tests(blocked), R, Said), R-Said, [yes-[informational-"PL-Unit: blocked blocked: why", informational-"No tests to run"]]).
law(said(run_tests(unwanted), R, Said), R-Said, [yes-[informational-"No tests to run"]]).
law(said(run_tests(held:blocked, [show_blocked(true)]), R, Said), R-Said,
    [yes-[informational-"one test is blocked:\nHERE:\n    test held:blocked: later", informational-"All 0 tests passed in N seconds (N cpu)"]]).
law(( said(run_tests(held:more_left), yes, Said), memberchk(warning-T, Said) ), T, ["HERE:\n    test held:more_left: Test succeeded with choicepoint"]).

% What is printed about a whole run.
law(said(run_tests(held), R, Said), R-Said, [yes-[
    informational-"Start unit: held",
    information-"[1/4] held:on_a_true_condition ..", information-"... passed (N sec)",
    information-"[2/4] held:known ..", information-"... fixme (N sec)",
    information-"[3/4] held:known_but_passes ..", information-"... passed (N sec)",
    information-"[4/4] held:more_left ..", warning-"HERE:\n    test held:more_left: Test succeeded with choicepoint",
    informational-"End unit held: passed (N sec CPU)",
    informational-"one test is blocked (use run_tests/2 with show_blocked(true) for details)",
    informational-"FIXME: 1 failed; 1 passed",
    informational-"All 4 (+-2 sub-tests) tests passed in N seconds (N cpu)"]]).
law(said(run_tests([right:same, wrong:fails]), R, Said), R-Said, [no-[
    informational-"Start unit: right",
    information-"[1/2] right:same ..", information-"... passed (N sec)",
    informational-"End unit right: passed (N sec CPU)",
    informational-"Start unit: wrong",
    information-"[2/2] wrong:fails ..", information-"... **FAILED (N sec)", error-"HERE:\n    test wrong:fails: failed",
    informational-"End unit wrong: **FAILED (N sec CPU)",
    error-"1 test failed", informational-"1 tests passed", informational-"Test run completed in N seconds (N cpu)"]]).
law(said(run_tests(right:same), R, Said), R-Said, [yes-[
    informational-"Start unit: right", information-"[1/1] right:same ..", information-"... passed (N sec)",
    informational-"End unit right: passed (N sec CPU)", informational-"test passed in N seconds (N cpu)"]]).
law(said(run_tests([right:same, wrong:fails], [silent(true)]), R, Said), R-Said, [no-[
    informational-"Start unit: right",
    information-"[1/2] right:same ..", information-"... passed (N sec)",
    informational-"End unit right: passed (N sec CPU)",
    informational-"Start unit: wrong",
    information-"[2/2] wrong:fails ..", information-"... **FAILED (N sec)", error-"HERE:\n    test wrong:fails: failed",
    informational-"End unit wrong: **FAILED (N sec CPU)",
    error-"1 test failed"]]).

% A long name leaves room for the outcome.
:- begin_tests(a_unit_with_a_long_name).
test(and_a_test_with_a_name_that_is_even_longer_than_that) :- true.
:- end_tests(a_unit_with_a_long_name).
law(( said(run_tests(a_unit_with_a_long_name), _, [_, _-T|_]), string_length(T, N) ), T/N, ["[1/1] a_unit_with_a_lon..en_longer_than_that .."/47]).

% Which tests run.
law(said(run_tests(nosuch), R, Said), R-Said, [existence_error(unit_test, nosuch)-[]]).
law(said(run_tests([right:same, nosuch]), R, Said), R-Said, [existence_error(unit_test, nosuch)-[]]).
law(said(run_tests(right:nosuch), R, Said), R-Said, [yes-[informational-"No tests to run"]]).
law(said(run_tests([]), R, Said), R-Said, [yes-[informational-"No tests to run"]]).
law(result(right:[same, nosuch, cut_in_the_body], R), R, [2/0]).
law(result([right:same, right:same], R), R, [2/0]).
law(result([right:same, [wrong:fails, [right:set]]], R), R, [2/1]).
law(run_tests(right, foo), x, raises(type_error(list, foo))).

% Options of a run hold until it ends, and the last of several counts.
setting(Name, Value) :- atom_concat(plunit_, Name, Flag), current_prolog_flag(Flag, Value).
:- begin_tests(settings).
test(output) :- setting(output, X), note(output(X)), setting(show_blocked, Y), note(blocked(Y)).
:- end_tests(settings).
law(( done(run_tests(settings, [output(always), show_blocked(false), show_blocked(true)]), L), setting(output, X), setting(show_blocked, Y) ), L/X/Y,
    [[output(always), blocked(true)]/on_failure/false]).
law(run_tests(settings, [output(foo)]), x, raises(type_error(oneof([always, on_failure]), foo))).
law(run_tests(settings, [jobs(0)]), x, raises(type_error(positive_integer, 0))).
law(run_tests(settings, [_]), x, raises(instantiation_error)).
changed(Options, Name, Value) :-
    setting(Name, Old), Back =.. [Name, Old],
    call_cleanup(( set_test_options(Options), setting(Name, Value) ), set_test_options(Back)).
law(changed([output(always)], output, V), V, [always]).
law(changed(output(always), output, V), V, [always]).
law(changed(timeout(5), timeout, V), V, [5.0]).
law(changed(run(make(all)), run, V), V, [make(all)]).
law(changed([show_blocked(true), show_blocked(false)], show_blocked, V), V, [false]).
law(set_test_options([]), x, [x]).
law(set_test_options(foo(1)), x, raises(domain_error(option, foo(1)))).
law(set_test_options([foo]), x, raises(domain_error(option, foo))).
law(set_test_options(_), x, raises(domain_error(option, _))).
law(set_test_options(silent(1)), x, raises(type_error(boolean, 1))).
law(set_test_options(load(foo)), x, raises(type_error(oneof([never, always, normal]), foo))).

% A test that an assertion of its body stops goes on and has failed.
:- begin_tests(assertions).
test(some) :- assertion(1 =:= 1), assertion(note(asserted)), assertion(1 =:= 2), note(goes_on), assertion(string_length(abc, 2)).
test(fixed, fixme(why)) :- assertion(true).
:- end_tests(assertions).
law(result(assertions:some, R), R, [0/1]).
law(done(run_tests(assertions:some), L), L, [[asserted, goes_on]]).
law(( said(run_tests(assertions:some, [output(always)]), no, Said), findall(G, ( member(error-T, Said), sub_string(T, B, _, _, "Assertion: "), sub_string(T, B, _, 0, G) ), Gs) ), Gs,
    [["Assertion: 1=:=2", "Assertion: string_length(abc,2)"]]).

% Questions about the tests.
law(( current_test_unit(U, O), memberchk(U, [right, wrong, blocked]) ), U-O, [right-[], wrong-[], blocked-[blocked(why)]]).
law(( plunit:current_test(repeated, N, _, _, O), memberchk(forall(G), O) ), N-G,
    [pairs-member(_-_, [1-2, 2-3, 3-5]), never-fail, with_the_rest-member(_, [1, 2])]).
law(( plunit:current_test(held, N, _, _, O), memberchk(fixme(R), O) ), N-R, [known-soon, known_but_passes-soon]).
law(running_tests, x, []).
:- begin_tests(asking).
test(which) :- running_tests.
:- end_tests(asking).
law(( said(run_tests(asking, [output(always)]), yes, Said), member(informational-T, Said), sub_string(T, _, _, _, running) ), T, ["PL-Unit: running asking:which at HERE"]).
law(( said(run_tests(held, [cleanup(false)]), _, _), said(test_report(fixme), yes, Said) ), Said,
    [[informational-"FIXME: 1 failed; 1 passed", informational-"FIXME: HERE: soon\nFIXME: HERE: passed soon"]]).
law(( said(run_tests(held), _, _), said(test_report(fixme), yes, Said) ), Said, [[]]).
law(test_report(foo), x, raises(domain_error(report_class, foo))).

% A unit in a text of its own.
loaded(Name, Text, Said) :-
    said(setup_call_cleanup(open_string(Text, S), load_files(user:Name, [stream(S), silent(true)]), close(S)), _, Said).
units(Name, Units) :- findall(U-Ts, ( current_test_unit(U, _), sub_atom(U, 0, _, _, Name), findall(T, plunit:current_test(U, T, _, _, _), Ts) ), Units).

% What cannot be a test is left out with an error.
law(loaded(bad_1, ":- begin_tests(bad_1).\ntest(a, [fail, throws(x)]) :- true.\n:- end_tests(bad_1).\n", L), L, [[error-plunit(incompatible_options, [fail, throws(x)])]]).
law(loaded(bad_2, ":- begin_tests(bad_2).\ntest(a, foo) :- true.\n:- end_tests(bad_2).\n", L), L, [[error-domain_error(plunit:test_option, foo)]]).
law(loaded(bad_4, ":- begin_tests(bad_4).\ntest(a, [setup(true), fail, setup(b), nondet]) :- true.\ntest(b, timeout(x)) :- true.\ntest(c, [X == 1, fail]) :- X = 1.\n:- end_tests(bad_4).\n", L), L,
    [[error-type_error(number, x), error-plunit(incompatible_options, [true([cmp('X', _ == 1)]), fail])]]).
law(units(bad, L), L, [[bad_1-[], bad_2-[], bad_4-[a]]]).
law(begin_tests(1), x, raises(type_error(atom, 1))).
law(begin_tests(_), x, raises(instantiation_error)).
law(begin_tests(foo, [blocked]), x, raises(domain_error(plunit:test_set_option, blocked))).
law(begin_tests(foo, [sto(1)]), x, raises(domain_error(sto, 1))).
law(begin_tests(foo, [occurs_check(1)]), x, raises(type_error(oneof([false, true, error]), 1))).
law(end_tests(foo), x, raises(context_error(plunit_close(foo, -)))).

% Loading a text again puts its tests in the place of the former ones. A unit whose
% declaration has changed comes last then.
law(( loaded(again, ":- begin_tests(again_a).\ntest(x) :- true.\ntest(y) :- true.\n:- end_tests(again_a).\n:- begin_tests(again_b).\ntest(x) :- true.\n:- end_tests(again_b).\n", []), units(again, L) ), L, [[again_a-[x, y], again_b-[x]]]).
law(( loaded(again, ":- begin_tests(again_b).\ntest(x) :- true.\n:- end_tests(again_b).\n:- begin_tests(again_a).\ntest(z) :- true.\n:- end_tests(again_a).\n", []), units(again, L) ), L, [[again_a-[z], again_b-[x]]]).
law(( loaded(again, ":- begin_tests(again_a, [blocked(x)]).\ntest(z) :- true.\n:- end_tests(again_a).\n:- begin_tests(again_b).\ntest(x) :- true.\n:- end_tests(again_b).\n", []), units(again, L) ), L, [[again_b-[x], again_a-[z]]]).

% A clause of a test can come from another sentence, and what looks like one outside
% of a unit is a clause like any other.
user:term_expansion(all_equal(N), Tests) :- findall((test(Name, X == I) :- X = I), ( between(1, N, I), atom_concat(eq, I, Name) ), Tests).
:- begin_tests(rewritten).
all_equal(3).
:- end_tests(rewritten).
test(outside, [foo]) :- true.
law(result(rewritten, R), R, [3/0]).
law(( plunit:current_test(rewritten, N, _, _, _) ), N, [eq1, eq2, eq3]).
law(clause(test(outside, O), B), O-B, [[foo]-true]).

% The text that a unit includes belongs to it, a file that it loads does not.
place(Dir) :- tmp_file(units, Dir), make_directory(Dir).
text(Dir, Name, Lines) :-
    directory_file_path(Dir, Name, File),
    setup_call_cleanup(open(File, write, S), forall(member(L, Lines), ( write(S, L), nl(S) )), close(S)).
in(Dir, Name, File) :- directory_file_path(Dir, Name, File).
with_files(Files, Dir, Goal) :-
    place(Dir),
    call_cleanup(( forall(member(Name-Lines, Files), text(Dir, Name, Lines)), once(Goal) ), delete_directory_and_contents(Dir)).
law(( with_files(['main.pl'-[":- begin_tests(with_text).", ":- include(more).", ":- load_files(other, [silent(true)]).", "test(own) :- true.", ":- end_tests(with_text)."],
                  'more.pl'-["test(included) :- true."],
                  'other.pl'-["test(other) :- true."]],
                 Dir, ( in(Dir, 'main.pl', F), load_files(user:F, [silent(true)]), findall(N, plunit:current_test(with_text, N, _, _, _), L) )) ), L, [[included, own]]).
% Without tests.
% A loading decision also applies to the remaining text of an open
% unit. Changing the flag back inside a skipped part has no effect.
switched(Mode,Names,Helper) :-
    Text = ":- begin_tests(switching).\ntest(before) :- true.\n:- set_prolog_flag(optimise,true).\ntest(after) :- true.\nadded_helper.\n:- set_prolog_flag(optimise,false).\ntest(again) :- true.\n:- end_tests(switching).\n",
    current_prolog_flag(optimise,Old),
    setup_call_cleanup(set_test_options(load(Mode)),
        ( loaded(switching,Text,[]), findall(N,plunit:current_test(switching,N,_,_,_),Names),
          ( current_predicate(plunit_switching:added_helper/0) -> Helper=yes ; Helper=no ) ),
        ( set_prolog_flag(optimise,Old), set_test_options(load(normal)) )).
law(switched(normal,N,H),N-H,[[before]-no]).
law(switched(always,N,H),N-H,[[before,after,again]-yes]).

law(( with_files(['main.pl'-[":- begin_tests(passed_over).", "test(a) :- true.", "p(1).", ":- end_tests(passed_over).", "p(2)."]],
                 Dir, ( in(Dir, 'main.pl', F),
                        setup_call_cleanup(set_test_options([load(never)]), load_files(passed_over:F, [silent(true)]), set_test_options([load(normal)])),
                        findall(X, passed_over:p(X), L), ( current_test_unit(passed_over, _) -> K = known ; K = unknown ) )) ), L-K, [[2]-unknown]).
% The tests of FILE.pl can be in FILE.plt.
law(( with_files(['prog.pl'-["prog(1)."], 'prog.plt'-[":- begin_tests(beside).", "test(a) :- user:prog(1).", ":- end_tests(beside)."]],
                 Dir, ( in(Dir, 'prog.pl', F), load_files(user:F, [silent(true)]), said(load_test_files([silent(true)]), yes, Said),
                        said(run_tests(beside), R, _), said(load_test_files([]), yes, Said2) )) ), Said-R-Said2,
    [[informational-"Found 1 .plt test files, loaded 1"]-yes-[informational-"Found 1 .plt test files, loaded 0"]]).

/* ----- Answers that are not settled ----- */

:- use_module(library(wfs)).
:- table unsettled/0, partly/1.
unsettled :- tnot(unsettled).
partly(1).
partly(2) :- unsettled.
:- begin_tests(unsettled_answers).
test(holds) :- unsettled.
test(all, all(X == [1,2])) :- partly(X).
test(each, forall(member(X, [1,2]))) :- partly(X).
:- end_tests(unsettled_answers).
:- begin_tests(after_unsettled).
test(settled, D == true) :- call_delays(partly(1), D).
:- end_tests(after_unsettled).
% The conditions of a test's answer stay with the test.
law(said(call_delays(run_tests(unsettled_answers), D), yes, _), D, [true]).
law(said(call_delays(run_tests([unsettled_answers, after_unsettled]), D), yes, _), D, [true]).

:- initialization(( check_laws('unit tests'), halt )).
