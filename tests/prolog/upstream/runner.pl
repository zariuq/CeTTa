% The test file may itself define test_main/0. Keep the driver separate.
'$cetta_test_entry' :-
    the_test(Os, G),
    ( member(occurs_check(Mode), Os) ->
        current_prolog_flag(occurs_check, Old),
        setup_call_cleanup(set_prolog_flag(occurs_check, Mode),
                           once(test_run(Os, G, R)),
                           set_prolog_flag(occurs_check, Old))
    ; once(test_run(Os, G, R))
    ),
    nl, write('#result '), test_print(R), nl.
test_print(R) :- write_term(R, [quoted(true)]).
test_run(Os, _, skipped) :- member(O, Os), test_skip(O), !.
test_run(Os, G, R) :- member(forall(Gen), Os), !,
    findall(Gen-Os-G, Gen, Cases), test_cases(Cases, R).
test_run(Os, G, R) :- test_one(Os, G, R).
test_cases([], pass).
test_cases([_-Os-G|Cs], R) :- test_one(Os, G, R1), ( R1 == pass -> test_cases(Cs, R) ; R = R1 ).
test_skip(blocked(_)).
test_skip(fixme(_)).
test_skip(condition(C)) :- \+ catch(C, _, fail).
test_one(Os, G, R) :-
    test_setup(Os, S),
    ( S == ok -> test_expect(Os, E), test_check(E, G, R) ; R = S ),
    ( member(cleanup(C), Os), catch(C, _, true) -> true ; true ).
test_setup(Os, S) :- ( member(setup(G), Os) -> ( catch(G, E, true) -> ( var(E) -> S = ok ; S = setup(E) ) ; S = setup_failed ) ; S = ok ).
test_expect([], true).
test_expect([O|Os], E) :- ( test_expects(O, E0) -> E = E0 ; test_expect(Os, E) ).
test_expects(fail, fail).
test_expects(false, fail).
test_expects(throws(E), throws(E)).
test_expects(true(T), post(T)).
test_expects(all(T), all(T)).
test_expects(set(T), set(T)).
test_expects(bag(T), bag(T)).
test_holds([]).
test_holds([C|Cs]) :- test_holds(C), test_holds(Cs).
test_holds(cmp(_, G)) :- call(G).
test_holds(G) :- G \= [], G \= [_|_], G \= cmp(_, _), call(G).
test_check(true, G, R) :- ( catch(G, E, true) -> ( var(E) -> R = pass ; R = raised(E) ) ; R = failed ).
test_check(fail, G, R) :- ( catch(G, E, true) -> ( var(E) -> R = succeeded ; R = raised(E) ) ; R = pass ).
test_check(post(T), G, R) :-
    ( catch(G, E, true) -> ( nonvar(E) -> R = raised(E) ; catch(test_holds(T), E2, true) -> ( var(E2) -> R = pass ; R = raised(E2) ) ; R = wrong(T) )
    ; R = failed ).
test_check(throws(X), G, R) :-
    ( catch(G, E, true) -> ( var(E) -> R = succeeded ; subsumes_term(X, E) -> R = pass ; R = raised(E) ) ; R = failed ).
test_check(all(T), G, R) :- test_answers(T, Op, X, L), catch(( findall(X, G, L1), C =.. [Op, L1, L], ( call(C) -> R = pass ; R = wrong(L1) ) ), E, R = raised(E)).
test_check(bag(T), G, R) :- test_answers(T, Op, X, L), catch(( findall(X, G, L1), msort(L1, L2), msort(L, L3), C =.. [Op, L2, L3], ( call(C) -> R = pass ; R = wrong(L2) ) ), E, R = raised(E)).
test_check(set(T), G, R) :- test_answers(T, Op, X, L), catch(( findall(X, G, L1), sort(L1, L2), sort(L, L3), C =.. [Op, L2, L3], ( call(C) -> R = pass ; R = wrong(L2) ) ), E, R = raised(E)).
test_answers(cmp(_, T), Op, X, L) :- !, T =.. [Op, X, L].
test_answers(T, Op, X, L) :- T =.. [Op, X, L].
