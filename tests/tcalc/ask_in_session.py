#!/usr/bin/env python3
"""Answers the questions of a program in a session, written as the program writes them.

    TCALC_SESSION=RUNNER TCALC_CETTA=CETTA ask_in_session.py --lang tcalc PROGRAM

RUNNER is tests/tcalc/tcalc_session_main.c, compiled. Each (query J ARG ...) of PROGRAM becomes (ask t (J ARG ...)) in a
session on the rest of it. The program lists the steps on which its answers rest, and this question does not ask for
them. So a test of answers that takes this command in place of cetta tests them where nobody reads the steps. A program
with other commands is run by CETTA as it stands.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

OTHERS = tuple(f"({command} " for command in ("derive", "fire", "step", "read-judgment"))


def forms(text):
    """The forms of a text, as they are written."""
    depth, start, found = 0, None, []
    for token in re.finditer(r'"(?:[^"\\]|\\.)*"|;[^\n]*|[()]|[^\s()";]+', text):
        if token[0][0] == ";":
            continue
        if not depth:
            start = token.start()
        depth += (token[0] == "(") - (token[0] == ")")
        if not depth:
            found.append(text[start:token.end()])
    return found


def parts(form):
    return forms(form[1:-1])


LITERAL = re.compile(r"true|false|-?\d+(\.\d+([eE][-+]?\d+)?|[eE][-+]?\d+)")


def nameless(text, names=()):
    """A term without the names of its bound variables."""
    if text[0] != "(":
        return f"^{names.index(text)}" if text in names else text
    inside = parts(text)
    if len(inside) == 2 and (inside[0] == "lam" or re.fullmatch(r'[^\s()"]+\.', inside[0])):
        return f"(lam {nameless(inside[1], (inside[0][:-1], *names))})"
    return f"({' '.join(nameless(part, names) for part in inside)})"


def output_widths(declarations):
    """The compact session protocol omits outputs already fixed by a call."""
    widths = {}
    for form in declarations:
        if not form.startswith("(mode "):
            continue
        _, head, *clauses = parts(form)
        for clause in clauses:
            if clause.startswith("(out "):
                widths[head] = len(parts(clause)) - 1
    return widths


class Question:
    """(query J ARG ...) or (query (J ARG ...)), and what a session is asked for it."""

    def __init__(self, form, widths=None):
        asked = parts(form)[1:]
        full = len(asked) == 1 and asked[0][0] == "("
        name, *arguments = parts(asked[0]) if full else asked
        given = [argument for argument in arguments if argument.startswith("(out ")]
        self.outputs = parts(given[0])[1:] if given else []
        self.judgment = name.strip('"')
        self.command = f"(ask t ({' '.join([name, *(a for a in arguments if a not in given), *self.outputs])}))"
        if full and widths and widths.get(name):
            self.outputs = arguments[-widths[name]:]


class Answers:
    """What a session says to one question after the other, with the terms in place of their numbers in its table."""

    def __init__(self):
        self.entries = {}

    def term(self, number, depth=0):
        entry = self.entries[number]
        if entry[0] != "(":
            return entry
        kind, *rest = parts(entry)
        if kind == "bound":
            return f"x{depth - 1 - int(rest[0])}"
        if kind == "lam":
            return f"(x{depth}. {self.term(int(rest[0]), depth + 1)})"
        if kind == "name":
            return f"@{rest[0]}"
        head = rest[0][1:-1]
        inside = [self.term(int(part), depth) for part in rest[1:]]
        if head == "@tuple":  # a name in front would be the head of another term: it is enclosed, and a literal follows the word
            first = inside[0] if inside and self.entries[int(rest[1])][0] == "(" else "("
            if LITERAL.fullmatch(first):
                inside.insert(0, head)
            elif first[0] != "(":
                inside[0] = f"({first})"
            return f"({' '.join(inside)})"
        return "(" + " ".join([head, *inside]) + ")" if inside else head

    def write(self, question, said):
        """The lines of a program for this question, without steps."""
        if said.startswith("error: "):  # it is not formed, or the operation has met a limit
            return [f"(queried {question.judgment} {'refused' if said.endswith('is not formed') else 'incomplete'})"]
        verdict, table, *answers = parts(said)[1:]
        _, _, first, *entries = parts(table)
        for number, entry in enumerate(entries, int(first)):
            self.entries[number] = entry
        if answers and parts(answers[0])[:1] == ["open"]:
            scoped = []
            for number, answer in enumerate(answers, 1):
                tag, *fields = parts(answer)
                assert tag == "open" and len(fields) >= 2 and fields[1].startswith("(instance "), answer
                scoped.append(f"(answer {question.judgment} {' '.join(fields)} (evidence {number}))")
            return [*scoped, f"(queried {question.judgment} {verdict})"]
        found = [" ".join(self.term(int(number)) for number in parts(answer)) for answer in answers]
        if verdict == "answered" and not found:  # it has left nothing open
            found = [" ".join(question.outputs)]
        return [*(f"(answer {question.judgment} {f'(arguments {values})' if values else 'arguments'} (evidence {number}))"
                  for number, values in enumerate(found, 1)), f"(queried {question.judgment} {verdict})"]


def main():
    text = Path(sys.argv[-1]).read_text()
    found = forms(text)
    widths = output_widths(found)
    questions = [Question(form, widths) for form in found if form.startswith("(query ")]
    with tempfile.TemporaryDirectory() as folder:
        page, commands = Path(folder) / "page.tcalc", Path(folder) / "commands"
        if any(form.startswith(OTHERS) for form in found):
            page.write_text(text)
            return subprocess.run([os.environ["TCALC_CETTA"], "--lang", "tcalc", page]).returncode
        page.write_text("".join(f"{form}\n" for form in found if not form.startswith("(query ")))
        commands.write_text("".join(f"{question.command}\n" for question in questions))
        done = subprocess.run([os.environ["TCALC_SESSION"], page, commands], capture_output=True, text=True)
    lines = done.stdout.splitlines()
    opening = len(lines) - len(questions)  # what the program says about its lemmas
    if done.stderr or opening < 0 or any(line.startswith("error: ") and not line.endswith("is not formed") for line in lines):
        print(done.stdout + done.stderr, end="")
        return done.returncode or 1
    answers = Answers()
    said = [written for question, line in zip(questions, lines[opening:]) for written in answers.write(question, line)]
    print("\n".join([*lines[:opening], *said]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
