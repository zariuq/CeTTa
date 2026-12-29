"""What a program shows at a terminal while somebody types.

    python3 tests/prolog/terminal.py CETTA [--swipl SWIPL] [NAME...]

Each case has a terminal of its own and runs a goal there, or a session at the
prompt. A case lists in turn what the program shows and what is typed when
that has appeared. A terminal shows typed lines itself; keys that are read one
by one do not appear. What is shown until the program has ended must be just
what is listed.

With --swipl the same cases go to SWI-Prolog, which must show the same.
"""
import argparse
import fcntl
import os
import pty
import re
import select
import struct
import sys
import termios
import time


class Key(str):
    """Typed, but not shown by the terminal."""


class AfterResize(str):
    """A line that lets a blocked reader continue at the new size."""

    def __new__(cls, text, rows, columns):
        line = super().__new__(cls, text)
        line.size = rows, columns
        return line


# A terminal type is chosen for the child process only. Neither a real
# terminal nor a termcap call in the parent supplies the expected bytes.
CAPABILITIES = {
    "terminal numbers and flags": (
        "xterm", "tty_get_capability(co,number,C),tty_get_capability(li,number,L),"
        "tty_get_capability(am,bool,A),writeln([C,L,A])", ["[80,24,on]\n"]),
    "terminal cursor": (
        "xterm", "tty_get_capability(cm,string,CM),atom(CM),tty_goto(3,4),tty_put(ab,1)",
        ["\x1b[5;4Hab"]),
    "terminal padding": (
        "xterm", "with_output_to(string(S),(tty_put('a$<0>b',1),tty_put([99],1))),"
        "S==\"\",write(done)", ["abcdone"]),
    "terminal absent capability": (
        "dumb", r"\+ tty_get_capability(cm,string,_),"
        "catch(tty_goto(1,1),error(existence_error(terminal_capability,cm),_),write(no_cursor))",
        ["no_cursor"]),
    "terminal absent description": (
        "absent-terminal-test", "catch(tty_get_capability(co,number,_),"
        "error(existence_error(terminal,'absent-terminal-test'),_),write(absent))", ["absent"]),
    "terminal absent environment": (
        None, "catch(tty_get_capability(co,number,_),error(existence_error(environment,'TERM'),_),"
        "write(missing))", ["missing"]),
    "terminal type errors": (
        "xterm", "catch(tty_get_capability(co,bad,_),error(domain_error(termcap_type,bad),_),write(a)),"
        "catch(tty_goto(a,1),error(type_error(integer,a),_),write(b)),"
        "catch(tty_put(x,_),error(instantiation_error,_),write(c)),"
        "catch(tty_put([0,97],1),error(representation_error(nul_terminated_string([0,97])),_),write(d)),"
        "catch(tty_put([382],1),error(representation_error(encoding),_),write(e))", ["abcde"]),
}


# name: (goal, what is shown and typed in turn)
GOALS = {
    "terminal dimensions": (
        "tty_size(Rows,Columns), \\+ tty_size(25,_), writeln(Rows-Columns)",
        ["24-80\n"]),
    "pretty printer follows terminal width": (
        "use_module(library(pprint)), tty_size(24,80), read(go), tty_size(31,103), "
        "print_term(a,[right_margin(M)]), writeln(M)",
        ["|: ", AfterResize("go.\n", 31, 103), "a95\n"]),
    "two terms": (
        "read(X), read(Y), print(X-Y), nl",
        ["|: ", "a.\n", "|: ", "b.\n", "a-b\n"]),
    "a term on two lines": (
        "read(X), print(X), nl",
        ["|: ", "foo(a,\n", "|: ", "b).\n", "foo(a,b)\n"]),
    "characters of two lines": (
        "get_char(X), get_char(Y), get_char(Z), get_char(U), print([X,Y,Z,U]), nl",
        ["|: ", "ab\n", "|: ", "cd\n", "[a,b,'\\n',c]\n"]),
    "after text without an end of line": (
        "write(abc), read(X), print(X), nl",
        ["abc", "a.\n", "a\n"]),
    "a prompt for one line": (
        "prompt1('x> '), read(X), read(Y), print(X-Y), nl",
        ["x> ", "a.\n", "|: ", "b.\n", "a-b\n"]),
    "another prompt": (
        "prompt(O, 'foo> '), read(X), print(O-X), nl",
        ["foo> ", "a.\n", "'|: '-a\n"]),
    "an empty prompt": (
        "prompt(O, ''), write(go), nl, read(X), print(O-X), nl",
        ["go\n", "a.\n", "'|: '-a\n"]),
    "after a line": (
        "write('abc\\n'), read(X), print(X), nl",
        ["abc\n|: ", "a.\n", "a\n"]),
    "after a blank": (
        "write('abc '), read(X), print(X), nl",
        ["abc ", "a.\n", "a\n"]),
    "one prompt after text": (
        "write(abc), prompt1('d> '), read(X), print(X), nl",
        ["abc d> ", "a.\n", "a\n"]),
    "one prompt after a blank": (
        "write('abc '), prompt1('d> '), read(X), print(X), nl",
        ["abc d> ", "a.\n", "a\n"]),
    "an empty prompt for one line": (
        "write(abc), prompt1(''), read(X), print(X), nl",
        ["abc", "a.\n", "a\n"]),
    "the position after a line that was typed": (
        "read(X), line_position(user_output, P), line_position(user_input, Q), "
        "line_position(user_error, R), print([X,P,Q,R]), nl",
        ["|: ", "a. b\n", "[a,5,5,5]\n"]),
    "one position for what is shown": (
        "write(abc), line_position(user_error, P), character_count(user_input, Q), "
        "byte_count(user_error, R), line_count(user_input, L), nl, print([P,Q,R,L]), nl",
        ["abc\n[3,3,3,0]\n"]),
    "a key": (
        "with_tty_raw(( write(go), flush_output, get_code(X) )), print(X), nl",
        ["go", Key("a"), "97\n"]),
    "two keys": (
        "with_tty_raw(( write(go), flush_output, get_code(X), get_code(Y) )), print(X-Y), nl",
        ["go", Key("ab"), "97-98\n"]),
    "nothing typed in time": (
        "wait_for_input([user_input], R, 0.2), print(R), nl",
        ["[]\n"]),
    "something typed in time": (
        "write(go), nl, wait_for_input([user_input], R, 5), print(R), nl",
        ["go\n", "a\n", "[user_input]\n"]),
    "reading by name": (
        "read_term(user_input, X, []), print(X), nl",
        ["|: ", "a.\n", "a\n"]),
    "lines": (
        "use_module(library(readutil)), read_line_to_string(user_input, L), "
        "read_line_to_string(user_input, M), print(L-M), nl",
        ["|: ", "ab\n", "|: ", "cd\n", "\"ab\"-\"cd\"\n"]),
    "the end typed": (
        "read(X), read(Y), print(X-Y), nl",
        ["|: ", Key("\x04"), "", "b.\n", "end_of_file-b\n"]),
    "whether there is more": (
        "( at_end_of_stream(user_input) -> print(end) ; print(more) ), nl",
        ["|: ", "a\n", "more\n"]),
    "after a line for the user": (
        "read(X), write(user_error, hello), nl(user_error), read(Y), print(X-Y), nl",
        ["|: ", "a.\n", "hello\n|: ", "b.\n", "a-b\n"]),
    "after text between two terms": (
        "read(X), write(hello), read(Y), print(X-Y), nl",
        ["|: ", "a.\n", "hello|: ", "b.\n", "a-b\n"]),
    "one prompt for characters": (
        "prompt1('d> '), get_char(X), get_char(Y), get_char(Z), get_char(U), print([X,Y,Z,U]), nl",
        ["d> ", "ab\n", "|: ", "cd\n", "[a,b,'\\n',c]\n"]),
    "another prompt for characters": (
        "prompt(_, 'p> '), get_char(X), get_char(Y), get_char(Z), get_char(U), "
        "print([X,Y,Z,U]), nl",
        ["p> ", "ab\n", "p> ", "cd\n", "[a,b,'\\n',c]\n"]),
    "after an error text": (
        "write(user_error, abc), read(X), print(X), nl",
        ["abc", "a.\n", "a\n"]),
    "more terms on a line": (
        "read(X), print(X), nl",
        ["|: ", "a. b. c.\n", "a\n"]),
    "terms of a line and one more": (
        "read(X), read(Y), read(Z), read(U), print([X,Y,Z,U]), nl",
        ["|: ", "a. b. c.\n", "|: ", "d.\n", "[a,b,c,d]\n"]),
    "the rest of the line is skipped": (
        "read(X), skip(10), read(Y), print(X-Y), nl",
        ["|: ", "a.\n", "|: ", "b.\n", "a-b\n"]),
    "after a tab": (
        "write('ab\\tc'), read(X), print(X), nl",
        ["ab\tc", "a.\n", "a\n"]),
    "a prompt of two lines": (
        "prompt1('two\\nlines> '), read(X), print(X), nl",
        ["two\nlines> ", "a.\n", "a\n"]),
    "an empty prompt, then the usual one": (
        "prompt1(''), write(go), nl, read(X), read(Y), print(X-Y), nl",
        ["go\n", "a.\n", "|: ", "b.\n", "a-b\n"]),
    "the text for one line is taken": (
        "prompt1(x), prompt1(X), print(X), nl, read(Y), print(Y), nl",
        ["x\nx", "a.\n", "a\n"]),
    "a stream that says it is no terminal": (
        "set_stream(user_input, tty(false)), write(go), nl, read(X), print(X), nl",
        ["go\n", "a.\n", "a\n"]),
    "a stream that says it is a terminal": (
        "set_stream(user_input, tty(true)), read(X), print(X), nl",
        ["|: ", "a.\n", "a\n"]),
    "while output is caught": (
        "with_output_to(string(S), read(X)), print(X-S), nl",
        ["|: ", "a.\n", "a-\"\"\n"]),
    "while output goes nowhere": (
        "open_null_stream(N), set_output(N), read(X), print(user_error, X), nl(user_error)",
        ["|: ", "a.\n", "a\n"]),
    "output to a file": (
        "tmp_file(x, F), open(F, write, S), write(go), nl, set_stream(S, alias(user_output)), "
        "read(X), close(S), print(X), nl",
        ["go\n", "a.\n", "a\n"]),
    "positions of input": (
        "stream_property(user_input, position(P)), read(X), "
        "stream_property(user_input, position(Q)), print([P,X,Q]), nl",
        ["|: ", "a.\n", "['$stream_position'(0,0,0,0),a,'$stream_position'(5,0,5,5)]\n"]),
    "see and seen": (
        "seeing(S), see(user_input), read(X), seen, print(X), nl",
        ["|: ", "a.\n", "a\n"]),
    "a protocol": (
        "tmp_file(x, F), protocol(F), write(abc), nl, get_char(X), get_char(Y), print(X-Y), "
        "nl, noprotocol, read_file_to_string(F, T, []), print(T), nl",
        ["abc\n|: ", "a\n", "a-'\\n'\n\"abc\\n|: a\\na-'\\\\n'\\n\"\n"]),
    "a prompt as option": (
        "read_term(X, [prompt('zz> ')]), print(X), nl",
        ["|: ", "a.\n", "a\n"]),
    "text between two characters": (
        "get_char(X), write(hello), get_char(Y), get_char(Z), get_char(U), print([X,Y,Z,U]), nl",
        ["|: ", "ab\n", "hello|: ", "cd\n", "[a,b,'\\n',c]\n"]),
}

# name: what is shown and typed in turn, from the first prompt to the end
SESSIONS = {
    "answers one by one": [
        "?- ", "X = 1 ; X = 2 ; X = 3.\n", "X = 1 ", Key(";"), ";\nX = 2 ", Key(";"),
        ";\nX = 3.\n\n?- ", "member(X, [a,b,c]).\n", "X = a ", Key(";"), ";\nX = b ", Key("."),
        ".\n\n?- ", "fail.\n", "false.\n\n?- ", "X = f(Y), Y = 1.\n", "X = f(1),\nY = 1.\n\n?- ",
        "halt.\n"],
    "other keys for an answer": [
        "?- ", "member(X, [a,b,c]).\n", "X = a ", Key(" "), ";\nX = b ", Key("\n"), ".\n\n?- ",
        "member(X, [a,b,c]).\n", "X = a ", Key("a"), ".\n\n?- ", "member(X, [a,b,c]).\n", "X = a ",
        Key("c"), ".\n\n?- ", "halt.\n"],
    "conditions of successive answers": [
        "?- ", "undefined ; true.\n", "undefined ", Key(";"), ";\ntrue.\n\n?- ",
        "dif(X,ban), undefined.\n", "dif(X, ban),\nundefined.\n\n?- ", "halt.\n"],
    "what keys an answer has": [
        "?- ", "member(X, [a,b]).\n", "X = a ", Key("z"),
        "\nUnknown action: z (h for help)\nAction? ", Key("."), ".\n\n?- ", "halt.\n"],
    "an answer in short and in full": [
        "?- ", "numlist(1, 20, L), member(X, [a,b]).\n",
        "L = [1, 2, 3, 4, 5, 6, 7, 8, 9|…],\nX = a ", Key("w"),
        "[write]\nL = [1, 2, 3, 4, 5, 6, 7, 8, 9|…],\nX = a ", Key("p"),
        "[print]\nL = [1, 2, 3, 4, 5, 6, 7, 8, 9|…],\nX = a ", Key("."), ".\n\n?- ", "halt.\n"],
    "a query on two lines": [
        "?- ", "X = [a,\n", "|    ", "b].\n", "X = [a, b].\n\n?- ", "halt.\n"],
    "reading in a query": [
        "?- ", "read(X).\n", "|: ", "foo.\n", "\nX = foo.\n\n?- ", "read(X), read(Y).\n", "|: ",
        "a. b.\n", "\nX = a,\nY = b.\n\n?- ", "get_char(C).\n", "|: ", "x\n", "\nC = x.\n\n?- ",
        "halt.\n"],
    "a query with an error": [
        "?- ", "set_prolog_flag(debug_on_error, false).\n", "true.\n\n?- ", "X = = 1.\n",
        "ERROR: Syntax error: Operator expected\nERROR: X = =\nERROR: ** here **\nERROR:  1 . \n?- ",
        "foo(.\n",
        "ERROR: Syntax error: Unexpected end of clause\nERROR: foo(\nERROR: ** here **\nERROR:  . \n?- ",
        "throw(foo).\n", "ERROR: Unhandled exception: Unknown message: foo\n?- ", "halt.\n"],
    "the end typed at the prompt": [
        "?- ", "X = 1.\n", "X = 1.\n\n?- ", Key("\x04"), "\n\n"],
    "a break": [
        "?- ", "break.\n", "[1]  ?- ", "X = 1.\n", "X = 1.\n\n[1]  ?- ", Key("\x04"),
        "\n\ntrue.\n\n?- ", "X = 2.\n", "X = 2.\n\n?- ", "halt.\n"],
    "the prompt from a program": [
        "?- ", "prolog.\n", "[1]  ?- ", "X = 1.\n", "X = 1.\n\n[1]  ?- ", Key("\x04"),
        "\n\ntrue.\n\n?- ", "halt.\n"],
    "variables of the prompt": [
        "?- ", "X = 5.\n", "X = 5.\n\n?- ", "Y = $X.\n", "Y = X, X = 5.\n\n?- ", "halt.\n"],
    "texts for the user": [
        "?- ", "print_message(error, format(\"one ~w\", [x])).\n", "ERROR: one x\ntrue.\n\n?- ",
        "print_message(warning, format(\"two\", [])).\n", "Warning: two\ntrue.\n\n?- ",
        "write(a).\n", "a\ntrue.\n\n?- ", "write(a), nl.\n", "a\ntrue.\n\n?- ", "halt.\n"],
    "interrupted": [
        "?- ", "write(on), nl, repeat, fail.\n", "on\n", Key("\x03"), "^CAction (h for help) ? ",
        Key("a"), "abort\n?- ", "X = 1.\n", "X = 1.\n\n?- ", "halt.\n"],
    "interrupted for a break": [
        "?- ", "write(on), nl, repeat, fail.\n", "on\n", Key("\x03"), "^CAction (h for help) ? ",
        Key("b"), "break\n[1]  ?- ", "X = 1.\n", "X = 1.\n\n[1]  ?- ", Key("\x04"),
        "\n\nAction (h for help) ? ", Key("a"), "abort\n?- ", "halt.\n"],
    "interrupted in a break": [
        "?- ", "break.\n", "[1]  ?- ", "write(on), nl, repeat, fail.\n", "on\n", Key("\x03"),
        "^CAction (h for help) ? ", Key("a"), "abort\n[1]  ?- ", Key("\x04"), "\n\ntrue.\n\n?- ",
        "halt.\n"],
    "interrupted in a goal that catches errors": [
        "?- ", "catch((write(on), nl, repeat, fail), E, true).\n", "on\n", Key("\x03"),
        "^CAction (h for help) ? ", Key("a"), "abort\n?- ", "halt.\n"],
    "a program that has a handler": [
        "?- ", "assertz((said(S) :- write(S), nl, assertz(stop))).\n", "true.\n\n?- ",
        "dynamic(stop/0), on_signal(int, _, user:said).\n", "true.\n\n?- ",
        "write(on), nl, repeat, stop, !.\n", "on\n", Key("\x03"), "^Cint\ntrue.\n\n?- ", "halt.\n"],
}


TRACE = "assertz((q(X):-p(X))),assertz(p(a)),trace,q(a),notrace,nodebug"
TRACES = {
    "skip a call": (TRACE, [
        "   Call: (1) q(a) ? ", Key("s"), "skip\n   Exit: (1) q(a) ? ", Key("l"), "leap\n"]),
    "finish the parent": (TRACE, [
        "   Call: (1) q(a) ? ", Key("c"), "creep\n   Call: (2) p(a) ? ", Key("u"),
        "up\n   Exit: (1) q(a) ? ", Key("l"), "leap\n"]),
    "retry the current frame": (TRACE, [
        "   Call: (1) q(a) ? ", Key("s"), "skip\n   Exit: (1) q(a) ? ", Key("r"),
        "retry\nretry q/1 at level 1\n   Call: (1) q(a) ? ", Key("n"), "no debug\n"]),
    "ignore the call": (TRACE, [
        "   Call: (1) q(a) ? ", Key("i"), "ignore\n   Exit: (1) q(a) ? ", Key("l"), "leap\n"]),
    "trace without stopping": ("leash(-all)," + TRACE, [
        "   Call: (1) q(a)\n   Call: (2) p(a)\n   Exit: (2) p(a)\n   Exit: (1) q(a)\n"]),
    "show only calls": ("visible(-exit),leash(-all)," + TRACE, [
        "   Call: (1) q(a)\n   Call: (2) p(a)\n"]),
}


def relative_levels(text):
    """Keep every level difference inside the traced program. The
    driver that called q/1 can have a different number of frames."""
    first = re.match(r"   Call: \(([0-9]+)\)", text)
    if not first:
        return text
    offset = int(first[1]) - 1
    return re.sub(r"(?<=: \()[0-9]+(?=\))|(?<=at level )[0-9]+",
                  lambda m: str(int(m[0]) - offset), text)


def shown(steps):
    """All that the terminal shows if every step goes well."""
    return "".join("" if isinstance(step, Key) else step for step in steps)


def echoes(terminal):
    """Whether the terminal itself shows what is typed."""
    return bool(termios.tcgetattr(terminal)[3] & termios.ECHO)


def run(command, steps, limit=20, *, trace=False, term="dumb"):
    """What command shows at a new terminal, and its exit status."""
    pid, terminal = pty.fork()
    if pid == 0:
        # A query may read its dimensions before the parent runs again.
        fcntl.ioctl(0, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))
        if term is None:
            os.environ.pop("TERM", None)
        else:
            os.environ["TERM"] = term
        os.environ.pop("COLUMNS", None)
        os.environ.pop("LINES", None)
        os.execvp(command[0], command)
    output, want, end = "", "", time.monotonic() + limit

    def more():
        """Read on; false when nothing more comes."""
        nonlocal output
        ready, _, _ = select.select([terminal], [], [], max(0, end - time.monotonic()))
        try:
            data = os.read(terminal, 65536) if ready else b""
        except OSError:
            data = b""
        output += data.decode("utf-8", "replace").replace("\r\n", "\n")
        return bool(data)

    going = True
    for number, step in enumerate(steps):
        if number % 2 == 0:
            want += step
            while going and len(relative_levels(output) if trace else output) < len(want):
                going = more()
        elif going:
            if isinstance(step, AfterResize):
                fcntl.ioctl(terminal, termios.TIOCSWINSZ, struct.pack("HHHH", *step.size, 0, 0))
            # Keys are for a program that has begun to read them one by one.
            while (step.isprintable() or step == "\n") and echoes(terminal) == isinstance(step, Key):
                if time.monotonic() >= end:
                    break
                time.sleep(0.001)
            os.write(terminal, step.encode())
            want += "" if isinstance(step, Key) else step
    while going:
        going = more()
    if time.monotonic() >= end:
        os.kill(pid, 9)
    _, status = os.waitpid(pid, 0)
    os.close(terminal)
    return (relative_levels(output) if trace else output), os.waitstatus_to_exitcode(status)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    parser.add_argument("--swipl")
    parser.add_argument("name", nargs="*")
    args = parser.parse_args()
    swi = [args.swipl, "-q"]
    ours = [args.cetta, "--lang", "prolog", "--profile", "swi"]
    wrong = count = 0
    for name, case in [*GOALS.items(), *SESSIONS.items(), *TRACES.items(), *CAPABILITIES.items()]:
        if args.name and name not in args.name:
            continue
        count += 1
        term = "dumb"
        if name in CAPABILITIES:
            term, *parts = case
            case = tuple(parts)
        if isinstance(case, tuple):
            goal, steps = case
            command = [*swi, "-g", f"({goal}), halt", "-t", "halt(7)"] if args.swipl else \
                      [*ours, "--query", f"({goal}), halt."]
        else:
            steps = case
            command = [*swi, "-Dreadline=false"] if args.swipl else [*ours, "--repl"]
        output, status = run(command, steps, trace=name in TRACES, term=term)
        if (output, status) != (shown(steps), 0):
            wrong += 1
            print(f"FAIL: {name}: expected {shown(steps)!r}, got {output!r}, exit {status}")
    if wrong:
        sys.exit(1)
    print(f"PASS: {count} programs at a terminal" + (", as in SWI-Prolog" if args.swipl else ""))


if __name__ == "__main__":
    main()
