% Other programs that a program starts, and what it is told about its own run.
:- use_module(laws).
:- use_module(library(process)).
:- use_module(library(thread)).
:- use_module(library(filesex)).
:- discontiguous law/3.

sh(Script, Options) :- process_create(path(sh), ['-c', Script], Options).
% A signal finds the program itself only after it has begun.
begun(P, Options) :- sh('exec sleep 5', [process(P)|Options]), sleep(0.1).
% The status of a script, and what it writes.
status(Script, Status) :- sh(Script, [process(P)]), process_wait(P, Status).
written(Program, Arguments, Options, Text) :-
    tmp_file_stream(File, S, [extension(txt)]),
    process_create(Program, Arguments, [stdout(stream(S)), process(P)|Options]),
    process_wait(P, exit(0)), close(S),
    read_file_to_string(File, Text, []), delete_file(File).

law(sh('exit 0', []), x, [x]).
law((catch(sh('exit 3', []), error(process_error(F, How), _), true), file_base_name(F, B), sub_atom(B, _, _, 0, sh)),
    How, [exit(3)]).
law(status('exit 3', S), S, [exit(3)]).
law(status('kill -9 $$', S), S, [killed(9)]).
law((process_create(path(sh), ['-c', 'exit "$1"', a, 4], [process(P)]), process_wait(P, S)), S, [exit(4)]).
law(written(path(echo), [a, "b c", 12, 1.5, [x, 1, "y"], file(d), 'é'], [], T), T, ["a b c 12 1.5 x1y d é\n"]).
law(written(path(cat), [], [stdin(null)], T), T, [""]).
law(written(path(sh), ['-c', 'echo "$A|$B"'], [environment(['A' = 1, 'B' = [x, "y"]])], T), T, ["1|xy\n"]).
law((setenv(cetta_law, seen), written(path(sh), ['-c', 'echo "$cetta_law|$A"'], [environment(['A' = 1])], T)), T,
    ["seen|1\n"]).
law((setenv(cetta_law, seen), written('/bin/sh', ['-c', 'echo "$cetta_law|$A"'], [env(['A' = 1])], T)), T,
    ["|1\n"]).
law((tmp_file(law, D), make_directory(D), written(path(pwd), [], [cwd(D)], T), delete_directory(D),
     file_base_name(D, B), split_string(T, "/", "\n", L), last(L, E), atom_string(B, E)), x, [x]).
law((begun(P, []), process_kill(P), process_wait(P, S)), S, [killed(15)]).
law((begun(P, []), process_kill(P, kill), process_wait(P, S)), S, [killed(9)]).
law((begun(P, []), process_kill(P, 1), process_wait(P, S)), S, [killed(1)]).
law((begun(P, [detached(true)]), process_group_kill(P), process_wait(P, S)), S, [killed(15)]).
law((begun(P, []), is_process(P), process_wait(P, S, [timeout(0)]), process_kill(P), process_wait(P, T)),
    S-T, [timeout-killed(15)]).
law((sh('exit 2', [process(P)]), process_wait(P, S, [timeout(infinite)])), S, [exit(2)]).
law((sh('exit 1', [process(P)]), sh('exit 2', [process(Q)]), process_wait(Q, S), process_wait(P, T)), S-T,
    [exit(2)-exit(1)]).
law((sh('exit 0', [process(P)]), process_wait(P, _), process_wait(P, _)), x, raises(system_error)).
% Waiting for the same child can cross a suspended turn. Another
% alternative must be able to observe it while it is still running.
law(( setup_call_cleanup(begun(P, []),
         first_solution(X, [(process_wait(P,_),X=ended),
                            (process_wait(P,timeout,[timeout(0)]),X=running)], []),
         ( catch(process_kill(P),_,true),catch(process_wait(P,_),_,true) )) ),
    X, [running]).
law(( first_solution(S,[status('exit 4',S)],[]) ), S, [exit(4)]).
law(( first_solution(V,[(sh('sleep 0.3',[]),V=finished),V=ready],[]) ), V, [ready]).
law(( first_solution(V,[(shell('sleep 0.3'),V=finished),V=ready],[]) ), V, [ready]).
law(( first_solution(R,[catch(sh('exit 7',[]),error(process_error(_,R),_),true)],[]) ), R, [exit(7)]).

law((process_id(P), integer(P), P > 1, is_process(P)), x, [x]).
law((member(X, [a, 1.5, "1", 0]), is_process(X)), X, []).
law((process_which(path(sh), F), is_absolute_file_name(F), access_file(F, execute)), x, [x]).
law((member(X, [path(no_such_program), f(x), no_such_program]), process_which(X, _)), X, []).

law(process_create(path(no_such_program), [], []), x,
    raises(existence_error(source_sink, path(no_such_program)))).
law(process_create(_, [], []), x, raises(instantiation_error)).
law(process_create(path(sh), [f(x)], []), x, raises(type_error(string, f(x)))).
law(process_create(path(sh), ['a\0\b'], []), x, raises(domain_error(text_non_zero_code, 'a\0\b'))).
law(process_create(path(sh), a, []), x, raises(type_error(list, a))).
law(process_create(path(sh), _, []), x, raises(instantiation_error)).
law((member(O, [foo, foo(1), foo = 1]), catch(process_create(path(true), [], [O]), error(E, _), true)), E,
    [domain_error(process_option, foo), domain_error(process_option, foo(1)),
     domain_error(process_option, foo = 1)]).
law((member(O, [stdout(foo), stdout("null"), stdout(_), stdout(null, x), process, cwd('/no/such'), env(a),
         detached(foo), priority(foo), priority(-30), stdin(stream(no_such_stream))]),
     catch(process_create(path(true), [], [O]), error(E, _), true)), E,
    [domain_error(process_stream, foo), type_error(process_stream, "null"), instantiation_error,
     type_error(option, stdout(null, x)), type_error(option, process), existence_error(directory, '/no/such'),
     type_error(list, a), type_error(bool, foo), type_error(integer, foo),
     domain_error(priority_option, -30), existence_error(stream, no_such_stream)]).
law((member(X, [a, _, 0, 100000000000000000000]), catch(process_wait(X, _), error(E, _), true)), E,
    [type_error(integer, a), instantiation_error, domain_error(not_less_than_one, 0),
     representation_error(int(100000000000000000000))]).
law((process_id(P), member(O, [foo, timeout(a), timeout(_), release(1.5)]),
     catch(process_wait(P, _, [O]), error(E, _), true)), E,
    [domain_error(process_wait_option, foo), type_error(timeout, a), instantiation_error,
     type_error(bool, 1.5)]).
law((process_id(P), member(S, [0, 100, foo, 'TERM', _, 1.5]), catch(process_kill(P, S), error(E, _), true)), E,
    [domain_error(signal, 0), domain_error(signal, 100), domain_error(signal, foo), domain_error(signal, 'TERM'),
     instantiation_error, type_error(signal, 1.5)]).
law(process_set_method(foo), x, raises(domain_error(process_create_method, foo))).
law(process_set_method(fork), x, [x]).
law(shell('exit 7', S), S, [7]).
law(shell('exit 0'), x, [x]).
law(shell('exit 7'), x, []).

% What the statistics count only grows, and a time is in milliseconds.
law((member(K, [runtime, cputime, process_cputime, real_time, walltime, inferences, atoms, modules, predicates, clauses,
         threads, engines, system_time, garbage_collection, epoch]),
     \+ catch(( statistics(K, X), ( number(X) -> true ; X = [N|_], number(N) ) ), _, fail)), K, []).
law((statistics(runtime, [A, _]), numlist(1, 20000, L), sum_list(L, _), statistics(runtime, [B, D]), integer(D),
     B >= A), x, [x]).
law((statistics(clauses, A), assertz(one_more(1)), assertz(one_more(2)), statistics(clauses, B), D is B - A), D,
    [2]).
law((statistics(epoch, E), get_time(T), E =< T, T - E < 3600), x, [x]).
law(statistics(nosuch, _), x, raises(domain_error(statistics_key, nosuch))).
law(statistics(1, _), x, raises(type_error(atom, 1))).
law(statistics(_, _), x, raises(instantiation_error)).
law(statistics(runtime, a), x, []).

:- initialization(( check_laws(programs), halt )).
