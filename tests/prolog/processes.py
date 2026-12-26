"""Programs of the SWI profile as processes: what they are given, the goal that follows
them, the status they end with, and what of their output is there while they run.

    python3 tests/prolog/processes.py CETTA [--swipl SWIPL] [NAME...]

A program is loaded and ends; with "prompt" it is followed by the prompt, which reads
the input. The flag toplevel_goal names what follows, and a program can set it.

With --swipl the same programs run on SWI-Prolog, which must do what is listed here.
"""
import argparse
import os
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

        for name, (how, program, arguments, given, output, status) in CASES.items():
            if args.name and name not in args.name:
                continue
            count += 1
            run = subprocess.run(started(how, program, arguments), input=given.encode(),
                                 stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=60)
            wrong += check(name, (output, status), (run.stdout.decode(), run.returncode))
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
