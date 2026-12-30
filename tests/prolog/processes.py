"""Programs of the SWI profile as processes: what they are given, the goal that follows
them, the status they end with, and what of their output is there while they run.

    python3 tests/prolog/processes.py CETTA [--swipl SWIPL] [NAME...]

A program is loaded and ends; with "prompt" it is followed by the prompt, which reads
the input. The flag toplevel_goal names what follows, and a program can set it.

With --swipl the same programs run on SWI-Prolog, which must do what is listed here.
"""
import argparse
import os
import resource
import select
import signal
import subprocess
import sys
import tempfile
import time

GOAL = ":- set_prolog_flag(toplevel_goal, %s).\n"
SCRIPT = ":- initialization(main, main).\n"
OPTIONS = SCRIPT + """opt_type(depth, depth, integer).
opt_type(v, verbose, boolean).
main(V) :- argv_options(V, P, O), print(P-O), nl.
"""
SHOW = """show(G) :- ( catch(G, error(E, _), true) -> true ; E = no ), ( var(E) -> print(G) ; print(E) ), nl.
"""
WORKERS = """run(Cleanup) :-
    setup_call_cleanup(true, (thread_send_message(main, ready), repeat, fail), Cleanup).
waits(Cleanup) :- thread_create(run(Cleanup), _), thread_get_message(ready).
looks(Last) :- with_mutex(looks, (flag(looks, N, N+1), (N+1 =:= Last -> print(all), nl, flush_output ; true))).
"""
SYSTEM = """old(S) :- open('/dev/stdout', append, S).
new(F, S) :- tmp_file(system, F), open(F, write, S).
writes(X) :- writeln(X), format(user_error, "~w error~n", [X]),
    format(atom(C), 'echo ~w shell; echo ~w fault >&2', [X, X]), shell(C).
holds(Old, F) :- read_file_to_string(F, T, []), format(Old, "~q~n", [T]), flush_output(Old).
"""
UNDEFINED = """:- table p/0, q/0, s/1.
p :- tnot(q).
q :- tnot(p).
s(X) :- member(X, [1, 2]), undefined.
"""
# name: (how, program, arguments, input, output, status)
CASES = {
    # The goal that follows the program. Its failure and its errors decide the status.
    "a goal instead of the prompt": (
        "program", GOAL % "g" + "g :- write(goal), nl.\n", [], "", "goal\n", 0),
    "a goal that fails": (
        "program", GOAL % "g" + "g :- write(goal), nl, fail.\n", [], "", "goal\n", 1),
    "a goal that halts": (
        "program", GOAL % "g" + "g :- write(goal), nl, halt(3).\n", [], "", "goal\n", 3),
    "a goal of a module, after the program's own": (
        "program", GOAL % "m:g(1)" + "m:g(X) :- write(goal(X)), nl.\n"
        ":- initialization(main, main).\nmain :- write(main), nl.\n", [], "", "main\ngoal(1)\n", 0),
    "the same at the prompt": (
        "prompt", GOAL % "m:g(1)" + "m:g(X) :- write(goal(X)), nl.\n"
        ":- initialization(main, main).\nmain :- write(main), nl.\n", [], "X = 1.\n",
        "main\ngoal(1)\n", 0),
    "a goal after what the program starts": (
        "program", GOAL % "user:g" + "g :- write(goal), nl.\n"
        ":- initialization((write(start), nl)).\n", [], "", "start\ngoal\n", 0),
    "the status that a goal asks for, after a mistake in the program": (
        "program", GOAL % "halt(4)" + ":- foo(.\n", [], "", "", 4),
    "a goal after mistakes in the program": (
        "program", GOAL % "g" + "g :- write(goal), nl.\n:- foo(.\n:- fail.\n", [], "", "goal\n", 0),
    "what the flag says at first": (
        "program", ":- current_prolog_flag(toplevel_goal, G), print(G), nl.\n", [], "", "halt\n", 0),
    "what the flag says before the prompt": (
        "prompt", ":- current_prolog_flag(toplevel_goal, G), print(G), nl.\n", [], "",
        "default\n\n", 0),
    "the prompt, named by the program": (
        "prompt", GOAL % "prolog", [], "X = 1.\n", "X = 1.\n\n\n", 0),
    # The arguments.
    "arguments": (
        "program", ":- initialization(main, main).\n"
        "main :- current_prolog_flag(argv, V), print(V), nl.\n", ["a", "-b", "--c=d", "", "é", "1"], "",
        "[a,'-b','--c=d','',é,'1']\n", 0),
    "no arguments": (
        "program", ":- current_prolog_flag(argv, V), print(V), nl.\n", [], "", "[]\n", 0),
    "the file that was named": (
        "program", ":- current_prolog_flag(associated_file, F), file_base_name(F, B), write(B), nl.\n",
        [], "", "program.pl\n", 0),
    "the last words of the command": (
        "program", ":- current_prolog_flag(os_argv, V), append(_, [X, Y], V), print(X-Y), nl.\n",
        ["a", "b"], "", "a-b\n", 0),
    # How a program ends.
    "a program that ends": ("program", ":- write(a), nl.\n", [], "", "a\n", 0),
    "conflicting weak imports keep earlier definitions and all disjoint ones": (
        "program", ":- use_module(library(dialect/sicstus4/lists)).\n"
        ":- use_module(library(lists)).\n"
        ":- initialization((predicate_property(prefix(_,_),imported_from(M)),"
        "prefix([first,second],[first]),numlist(2,3,L),writeln(M-L))).\n",
        [], "", "sicstus4_lists-[2,3]\n", 0),
    "main ends": ("program", ":- initialization(main, main).\nmain.\n", [], "", "", 0),
    "main fails": ("program", ":- initialization(main, main).\nmain :- fail.\n", [], "", "", 1),
    "main throws": ("program", ":- initialization(main, main).\nmain :- throw(x).\n", [], "", "", 2),
    "main halts": ("program", ":- initialization(main, main).\nmain :- halt(5).\n", [], "", "", 5),
    "main leaves other answers": (
        "program", ":- initialization(main, main).\nmain :- member(X, [1, 2]), print(X), nl.\n",
        [], "", "1\n", 0),
    # A script gets its arguments from library(main), which also reads the options in them.
    "a script": (
        "program", SCRIPT + "main(V) :- print(V), nl.\n", ["a", "-b", "--c=d"], "", "[a,'-b','--c=d']\n", 0),
    "a script that fails": ("program", SCRIPT + "main(_) :- fail.\n", [], "", "", 1),
    "a script that throws": ("program", SCRIPT + "main(_) :- throw(x).\n", [], "", "", 2),
    "a script that halts": (
        "program", SCRIPT + ":- at_halt((write(bye), nl)).\nmain([X]) :- atom_number(X, N), halt(N).\n",
        ["5"], "", "bye\n", 5),
    "the options of a script": (
        "program", OPTIONS, ["in", "--depth=3", "-v", "out"], "", "[in,out]-[depth(3),verbose(true)]\n", 0),
    "a wrong value of an option": ("program", OPTIONS, ["in", "--depth=x"], "", "", 1),
    "an unknown option": ("program", OPTIONS, ["-x"], "", "", 1),
    "help about the options": ("program", OPTIONS, ["--help"], "", "", 0),
    "a status for wrong options": (
        "program", SCRIPT + "opt_type(v, verbose, boolean).\n"
        "main(V) :- argv_options(V, _, _, [on_error(halt(4))]).\n", ["-x"], "", "", 4),
    "a wrong option that is caught": (
        "program", SCRIPT + "main(V) :- catch(argv_options(V, _, _, []), error(E, _), ( print(E), nl )).\n",
        ["-x"], "", "opt_error(unknown_option(user:x))\n", 0),
    "what to spy on is no predicate": (
        "program", SCRIPT + "main(_) :- cli_parse_debug_options([spy(\"p(\")], _).\n", [], "", "", 1),
    "a script that goes on at the prompt": (
        "prompt", SCRIPT + "main(_) :- write(main), nl, cli_enable_development_system.\n", ["a"],
        "X = 1.\n", "main\nX = 1.\n\n\n", 0),
    "a directive halts": (
        "program", ":- write(a), nl, halt(6).\n:- write(b), nl.\n", [], "", "a\n", 6),
    "a started goal halts after the program": (
        "program", ":- initialization(halt(7)).\n:- write(a), nl.\n", [], "", "a\n", 7),
    "what is called at the end": (
        "program", ":- at_halt((write(bye), nl)).\n:- write(a), nl.\n", [], "", "a\nbye\n", 0),
    "a query halts": ("prompt", "", [], "write(a), nl, halt(8).\nwrite(b), nl.\n", "a\n", 8),
    # Other threads get the ball of halt/1, and some time for what they still have to do.
    "every worker cleans up": (
        "program", WORKERS + ":- waits(looks(3)), waits(looks(3)), waits(looks(3)), halt(37).\n",
        [], "", "all\n", 37),
    "a worker that never ends beside others": (
        "program", WORKERS + ":- set_prolog_flag(halt_grace_time, 0.4).\n"
        ":- waits((repeat, fail)), waits(looks(2)), waits(looks(2)), halt(6).\n", [], "", "all\n", 6),
    "a worker that catches the end": (
        "program", WORKERS + ":- thread_create((catch(run(true), unwind(halt(S)), (print(S), nl)),\n"
        "                  print(more), nl), _), thread_get_message(ready), halt(5).\n", [], "", "5\n", 5),
    "a worker that ends the program": (
        "program", WORKERS + ":- thread_create((thread_get_message(go), halt(4)), T),\n"
        "   thread_send_message(T, go), thread_join(T), print(after), nl.\n", [], "", "", 4),
    # The descriptors 0 to 2 can become those of other streams, also for what is started.
    "output and errors to two files": (
        "program", SYSTEM + ":- old(Old), new(A, SA), new(B, SB), set_system_IO(user_input, SA, SB),\n"
        "   writes(a), flush_output, holds(Old, A), holds(Old, B).\n", [], "",
        '"a\\na shell\\n"\n"a error\\na fault\\n"\n', 0),
    "streams that cannot be it": (
        "program", SYSTEM + ":- open_null_stream(N), open_string(\"a\", S), member(I-O-E,\n"
        "      [S-user_output-user_error, user_input-N-user_error, user_input-user_output-N, no-N-N,\n"
        "       user_output-user_output-user_error, user_input-user_input-user_error]),\n"
        "   catch(set_system_IO(I, O, E), error(R, _), true), arg(1, R, T), writeln(T), fail ; writeln(end).\n",
        [], "", "file_stream\nfile_stream\nfile_stream\nstream\nread\nwrite\nend\n", 0),
    # An answer that is neither true nor false.
    "an undefined answer": (
        "prompt", UNDEFINED, [], "p.\nonce(s(X)), Y = f(X, Z).\nundefined.\n",
        "% WFS residual program\n    p :-\n        tnot(q).\n    q :-\n        tnot(p).\np.\n\n"
        "% WFS residual program\n    s(1) :-\n        undefined.\nX = 1,\nY = f(1, Z),\ns(1).\n\n"
        "undefined.\n\n\n", 0),
    "an undefined answer in one word": (
        "prompt", UNDEFINED + ":- set_prolog_flag(toplevel_list_wfs_residual_program, false).\n", [],
        "p.\nonce(s(X)), Y = f(X, Z).\n", "undefined.\n\nX = 1,\nY = f(1, Z),\nundefined.\n\n\n", 0),
    "the input of the prompt ends": ("prompt", "", [], "write(a), nl.\n", "a\ntrue.\n\n\n", 0),
    # The three standard streams share a position, and each can leave it.
    "one position for the standard streams": ("program", SHOW + """:- initialization(main).
main :-
    show(line_count(user_output, _)), show(line_count(user_input, _)), show(line_count(user_error, _)),
    show(byte_count(user_output, _)), show(character_count(user_input, _)),
    show(line_position(user_input, _)), write(abc), show(line_position(user_input, _)),
    set_stream(user_input, line_position(20)), show(line_position(user_output, _)),
    show(line_position(user_error, _)), write(user_error, abc), show(line_position(user_output, _)),
    set_stream(user_output, record_position(false)), show(line_position(user_output, _)),
    show(line_position(user_error, _)), write(abc), show(line_position(user_error, _)),
    set_stream(user_output, record_position(true)), show(line_position(user_output, _)),
    write(user_error, def), show(line_position(user_output, _)), show(line_position(user_input, _)).
""", [], "", """line_count(user_output,0)
line_count(user_input,1)
line_count(user_error,2)
byte_count(user_output,76)
character_count(user_input,103)
line_position(user_input,0)
abcline_position(user_input,3)
line_position(user_output,20)
line_position(user_error,0)
line_position(user_output,3)
permission_error(property,position,user_output)
line_position(user_error,0)
abcline_position(user_error,0)
line_position(user_output,0)
line_position(user_output,0)
line_position(user_input,3)
""", 0),
    "an error stream without a position": ("program", SHOW + """:- initialization(main).
main :-
    set_stream(user_error, record_position(false)), show(line_position(user_error, _)),
    write(abc), write(user_error, def), show(line_position(user_input, _)),
    set_stream(user_error, record_position(true)), show(line_position(user_error, _)),
    write(user_error, abc), show(line_position(user_output, _)), show(line_count(user_error, _)),
    write(user_error, abc), show(line_position(user_error, _)), show(line_count(user_output, _)).
""", [], "", """permission_error(property,position,user_error)
abcline_position(user_input,3)
line_position(user_error,0)
line_position(user_output,0)
line_count(user_error,1)
line_position(user_error,6)
line_count(user_output,6)
""", 0),
    # Here the program alone is what runs, for a library that it loads can change how clauses are run.
    "errors that name a term with the variable of the result": (
        "program", """:- initialization(main).
in_list :- X is [1|X].
in_sum :- X is [1|X]+1.
in_max :- X is max([a|X], 2).
in_inner_list :- X is [[1|X]].
in_second :- X is [1, X].
before :- L = [1, 2|X], X is L.
bound_later :- X is [b|X], X = 1.
in_condition :- ( X is [1|X] -> true ; true ).
compared :- [1|X] < X.
main :- G = [in_list, in_sum, in_max, in_inner_list, in_second, before, bound_later, in_condition,
             compared], shown(G).
shown([]).
shown([G|Gs]) :- catch(G, error(E, _), true), numbervars(E, 0, _), print(G-E), nl, shown(Gs).
""", [], "", """in_list-type_error(character,[1|A])
in_sum-type_error(character,[1|A])
in_max-type_error(character,[a|A])
in_inner_list-type_error(character,[1|A])
in_second-type_error(character,[1,A])
before-type_error(character,[1,2|A])
bound_later-type_error(character,[b|A])
in_condition-type_error(character,[1|A])
compared-type_error(character,[1|A])
""", 0),
}

TALK = """:- initialization(main).
main :- write(ready), nl, answer.
answer :-
    read_line_to_string(user_input, L),
    ( L == "end" -> true ; write(L), nl, write(rest), answer ).
"""
KILLED = """:- initialization(main).
main :- write(one), nl, write(two), nl, write(three), sleep(60).
"""
INTERRUPTED = """:- initialization(main, main).
main(_) :- setup_call_cleanup(( write(ready), nl ), sleep(60), ( write(cleaned), nl )), write(after), nl.
"""
BOTH = """:- initialization(main).
main :- write(a), nl, write(user_error, b), nl(user_error), write(c), nl,
    format(user_error, "d~n", []), write(e), write(user_error, f), nl(user_error), nl,
    print_message_lines(user_error, 'g ', ['h'-[], nl]), write(i), nl.
"""


# What SWI-Prolog 10.1.21 does otherwise than its manual says.
OWN = {
    "output and errors to one file": (
        "program", SYSTEM + ":- old(Old), new(A, SA), set_system_IO(user_input, SA, SA), writes(a), writes(b),\n"
        "   flush_output, holds(Old, A).\n", [], "",
        '"a\\na error\\na shell\\na fault\\nb\\nb error\\nb shell\\nb fault\\n"\n', 0),
    "output and errors in each other's place": (
        "program", SYSTEM + ":- old(Old), new(A, SA), new(B, SB), set_system_IO(user_input, SA, SB),\n"
        "   set_system_IO(user_input, user_error, user_output), writes(a), flush_output,\n"
        "   holds(Old, A), holds(Old, B).\n", [], "",
        '"a error\\na fault\\n"\n"a\\na shell\\n"\n', 0),
    "input that goes on where the program stopped": (
        "program", SYSTEM + ":- new(A, SA), format(SA, \"one. two.~nthree~n\", []), close(SA), open(A, read, S),\n"
        "   read(S, X), writeln(X), flush_output, set_system_IO(S, user_output, user_error),\n"
        "   shell(cat), read(user_input, end_of_file), writeln(end).\n", [], "", "one\n two.\nthree\nend\n", 0),
}


def crowded(start):
    """Without room for the copies of the three nothing changes."""
    limit = lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (48, 48))
    run = subprocess.run(start, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                         text=True, timeout=60, preexec_fn=limit)
    return run.stdout


CROWDED = SYSTEM + """:- initialization(main).
fill :- catch(open('/dev/null', read, _), _, fail), !, fill.
fill.
main :- new(_, S), fill, catch(set_system_IO(user_input, S, S), error(E, _), true), functor(E, N, _), writeln(N),
    forall(( stream_property(X, file_name('/dev/null')) ), close(X)), writeln(here), shell('echo shell').
"""


def command(args, how, path, arguments):
    if args.swipl:
        return [args.swipl, "-q"] + (["-t", "halt"] if how == "program" else ["--no-tty"]) + [path] + arguments
    return [args.cetta, "--lang", "prolog", "--profile", "swi"] + (
        [path] if how == "program" else ["--repl", path]) + (["--"] + arguments if arguments else [])


def check(name, want, got):
    if want == got:
        return 0
    print(f"FAIL: {name}: expected {want}, got {got}")
    return 1


def talk(start):
    """Every line is there before the next one is asked for, also in a pipe."""
    run = subprocess.Popen(start, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                           stderr=subprocess.DEVNULL, text=True)
    alarm = signal.signal(signal.SIGALRM, lambda *_: run.kill())
    signal.alarm(30)
    seen = [run.stdout.readline()]
    try:
        for line in ("one", "two"):
            run.stdin.write(line + "\n")
            run.stdin.flush()
            seen.append(run.stdout.readline())
        run.stdin.write("end\n")
        run.stdin.close()
    except BrokenPipeError:
        pass
    seen.append(run.stdout.read())
    status = run.wait()
    signal.alarm(0)
    signal.signal(signal.SIGALRM, alarm)
    return seen, status


# The program must publish 'ready' before we offer the rest of the input.
# This tests progress even if the program runs on a single processor.
CHILD_READ = """
    thread_create((thread_send_message(main, reading), %s, thread_send_message(main, got(X))), T),
    thread_get_message(reading), writeln(ready), flush_output,
    thread_join(T, true), thread_get_message(got(V)), writeln(V)"""
PARENT_READ = """
    thread_create((thread_get_message(go), writeln(ready), flush_output), T),
    thread_send_message(T, go), %s, thread_join(T, true), writeln(X)"""
WAIT_INPUT = "wait_for_input([user_input], X, infinite)"
# name: goal, bytes available at entry, bytes supplied after 'ready', remaining output
READS = {
    "a worker reading a partial term": (
        CHILD_READ % "read(X)", b"pair(a,", b"b).\n", "pair(a,b)\n"),
    "a worker reading a split character": (
        CHILD_READ % "get_code(X)", b"\xe2", b"\x96\xb6", "9654\n"),
    "a worker copying a fixed length": (
        CHILD_READ % "with_output_to(string(X), copy_stream_data(user_input, current_output, 5))",
        b"ab", b"cdef", "abcde\n"),
    "a worker waiting for input": (
        CHILD_READ % WAIT_INPUT, b"", b"x", "[user_input]\n"),
    "the caller waiting for input": (
        PARENT_READ % "wait_for_input([0,user_input], X, infinite)", b"", b"x",
        "[0,user_input]\n"),
    "an engine waiting for input": (
        PARENT_READ % "(engine_create(Y, read(Y), E), engine_next(E, X), engine_destroy(E))",
        b"", b"ok.\n", "ok\n"),
    "two callers while an engine awaits input": (
        "engine_create(_, (engine_fetch(A),thread_send_message(main,reading),read(X),"
        "engine_yield(A-X),engine_fetch(B),engine_yield(B)),E),"
        "thread_create(engine_post(E,first,first-ok),T),thread_get_message(reading),"
        "thread_create((thread_send_message(main,trying),engine_post(E,second,second)),U),"
        "thread_get_message(trying),garbage_collect,writeln(ready),flush_output,"
        "thread_join(T,true),thread_join(U,true),engine_destroy(E),writeln(joined)",
        b"o", b"k.\n", "joined\n"),
    "the first ready answer cancels the waiter": (
        "first_solution(X, [(wait_for_input([user_input], _, infinite), X = blocked), X = ready], []), "
        "writeln(X), flush_output", b"", b"", ""),
    "a signal does not discard the unfinished read": (
        "thread_create((thread_get_message(go), "
        "thread_signal(main, (garbage_collect, writeln(ready), flush_output))), T), "
        "thread_send_message(T, go), read(X), writeln(X), thread_join(T, true)",
        b"f(", b"x).\n", "f(x)\n"),
    "an exception cancels a waiting read": (
        "thread_create((thread_send_message(main, reading), read(_)), T), thread_get_message(reading), "
        "thread_signal(T, throw(stopped)), thread_join(T, exception(stopped)), writeln(ready), "
        "flush_output", b"", b"", ""),
    "a cancelled input wait leaves the stream open": (
        "thread_create((thread_send_message(main, reading), wait_for_input([user_input], _, infinite)), T), "
        "thread_get_message(reading), thread_signal(T, throw(stopped)), "
        "thread_join(T, exception(stopped)), writeln(ready), flush_output, read(X), writeln(X)",
        b"", b"ok.\n", "ok\n"),
    "a reader retains the stream timeout": (
        CHILD_READ % "(set_stream(user_input, timeout(0.01)), catch(read(_), error(X,_), true))",
        b"", b"", "timeout_error(read,user_input)\n"),
}


def read_after_notice(start, prefix, suffix):
    with subprocess.Popen(start, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as run:
        try:
            if prefix:
                run.stdin.write(prefix)
            if not select.select([run.stdout], [], [], 10)[0]:
                return "no notice"
            notice = run.stdout.readline()
            # Keep the pipe open for tests where a timeout or cancellation
            # must happen before the program exits.
            if not suffix:
                run.wait(timeout=10)
            out, errors = run.communicate(suffix, timeout=10)
            if run.returncode:
                return run.returncode, errors.decode(errors="replace")
            return (notice + out).decode()
        finally:
            if run.poll() is None:
                run.kill()


# Do not read the pipe until a different execution has reported on
# the other stream. A large term crosses several output boundaries.
WRITES = {
    "padding": ("tab(262153),write(end)", b" " * 262153 + b"end"),
    "term": ("numlist(1,27000,L),writeq(L)",
             ("[" + ",".join(map(str, range(1, 27001))) + "]").encode()),
    "characters": (
        "length(L,30000),maplist(=(30028),L),string_codes(S,L),"
        "open_string(S,P),copy_stream_data(P,user_output,26747),close(P)",
        "界".encode() * 26747),
}


def write_after_notice(start, want):
    with subprocess.Popen(start, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          stdin=subprocess.DEVNULL, bufsize=0) as run:
        try:
            if not select.select([run.stderr], [], [], 10)[0]:
                return "no notice"
            notice = run.stderr.readline()
            out, errors = run.communicate(timeout=10)
            if run.returncode or notice != b"ready\n" or errors:
                return run.returncode, notice, errors[:200]
            if out != want:
                return f"{len(out)} bytes, expected {len(want)}, ending in {out[-20:]!r}"
            return "ready and correct"
        finally:
            if run.poll() is None:
                run.kill()


def killed(start, path):
    """The lines that a file has when the program that writes it is killed."""
    with open(path, "wb") as output:
        run = subprocess.Popen(start, stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.DEVNULL)
    end = time.monotonic() + 30
    while time.monotonic() < end and run.poll() is None and open(path).read().count("\n") < 2:
        time.sleep(0.02)
    run.kill()
    run.wait()
    return open(path).read()


def interrupted(start):
    """What a script still says when it is interrupted, and its status."""
    run = subprocess.Popen(start, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=subprocess.DEVNULL, text=True)
    first = run.stdout.readline()
    time.sleep(0.2)
    run.send_signal(signal.SIGINT)
    try:
        rest, _ = run.communicate(timeout=30)
    except subprocess.TimeoutExpired:
        run.kill()
        rest, _ = run.communicate()
    return first + rest, run.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    parser.add_argument("--swipl")
    parser.add_argument("name", nargs="*")
    args = parser.parse_args()
    args.cetta = os.path.abspath(args.cetta)
    wrong = count = 0
    with tempfile.TemporaryDirectory() as work:
        path = os.path.join(work, "program.pl")

        def started(how, program, arguments=()):
            with open(path, "w", encoding="utf8") as file:
                file.write(program)
            return command(args, how, path, list(arguments))

        cases = CASES if args.swipl else {**CASES, **OWN}
        for name, (how, program, arguments, given, output, status) in cases.items():
            if args.name and name not in args.name:
                continue
            count += 1
            run = subprocess.run(started(how, program, arguments), input=given.encode(),
                                 stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=60)
            wrong += check(name, (output, status), (run.stdout.decode(), run.returncode))
        for name, (goal, prefix, suffix, want) in READS.items():
            if args.name and name not in args.name:
                continue
            count += 1
            program = ":- use_module(library(thread)).\n" + SCRIPT + "main(_) :- " + goal + ".\n"
            got = read_after_notice(started("program", program), prefix, suffix)
            wrong += check(name, "ready\n" + want, got)
        notice = "thread_get_message(writing),writeln(user_error,ready),flush_output(user_error)"
        for kind, (write, want) in WRITES.items():
            for child in (True, False):
                name = ("worker" if child else "caller") + " writing " + kind
                if args.name and name not in args.name:
                    continue
                count += 1
                writer = "thread_send_message(" + ("main" if child else "T") + ",writing)," + write + ",flush_output"
                first, second = (writer, notice) if child else (notice, writer)
                program = (SCRIPT + "main(_) :- thread_create((" + first + "),T)," +
                           second + ",thread_join(T,true).\n")
                wrong += check(name, "ready and correct", write_after_notice(started("program", program), want))
        name = "two callers while an engine awaits output"
        if not args.name or name in args.name:
            count += 1
            write, want = WRITES["padding"]
            program = (SCRIPT + "main(_) :- engine_create(_, (engine_fetch(A),"
                       "thread_send_message(main,writing)," + write + ",flush_output,"
                       "engine_yield(A),engine_fetch(B),engine_yield(B)),E),"
                       "thread_create(engine_post(E,first,first),T),thread_get_message(writing),"
                       "thread_create((thread_send_message(main,trying),engine_post(E,second,second)),U),"
                       "thread_get_message(trying),writeln(user_error,ready),flush_output(user_error),"
                       "thread_join(T,true),thread_join(U,true),engine_destroy(E).\n")
            wrong += check(name, "ready and correct", write_after_notice(started("program", program), want))
        name = "no room for the three descriptors"
        if not args.swipl and (not args.name or name in args.name):
            count += 1
            wrong += check(name, "io_error\nhere\nshell\n", crowded(started("program", CROWDED)))
        if not args.name:
            count += 4
            wrong += check("a conversation", (["ready\n", "one\n", "resttwo\n", "rest"], 0),
                           talk(started("program", TALK)))
            wrong += check("a program that is killed", "one\ntwo\n",
                           killed(started("program", KILLED), os.path.join(work, "output")))
            wrong += check("a script that is interrupted", ("ready\ncleaned\n", 1),
                           interrupted(started("program", INTERRUPTED)))
            run = subprocess.run(started("program", BOTH), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True, timeout=60)
            wrong += check("output and errors in one pipe", "a\nb\nc\nd\nf\ne\ng h\ni\n", run.stdout)
    if wrong:
        sys.exit(1)
    print(f"PASS: {count} programs as processes" + (", as in SWI-Prolog" if args.swipl else ""))


if __name__ == "__main__":
    main()
