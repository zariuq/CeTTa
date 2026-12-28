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


def ports(declarations):
    """Map each input and output to its place in a full claim."""
    modes = {}
    for form in declarations:
        if not form.startswith("("):
            continue
        fields = parts(form)
        if fields[:1] != ["mode"]:
            continue
        _, name, sources, *rest = fields
        inputs = parts(sources)[1:]
        outputs = parts(rest[0])[1:] if rest and parts(rest[0])[:1] == ["out"] else []
        # Named fields give the order directly. Typed modes can permute
        # fields by giving their zero-based declaration positions.
        positions = inputs + outputs
        order = list(map(int, positions)) if all(p.isdigit() for p in positions) else list(range(len(positions)))
        modes[name] = order[:len(inputs)], order[len(inputs):]
    return modes


class Question:
    """A full claim names all ports. A short query names inputs, then optionally an output tuple."""

    def __init__(self, form, modes):
        asked = parts(form)[1:]
        full = len(asked) == 1 and asked[0].startswith("(")
        name, *arguments = parts(asked[0]) if full else asked
        self.judgment = name.strip('"')
        inputs, outputs = modes.get(self.judgment, (list(range(len(arguments))), []))
        if not full and len(arguments) == len(inputs) + 1 and arguments[-1].startswith("("):
            # A term headed by out in an input position is ordinary data.
            tail = parts(arguments[-1])
            if tail[:1] == ["out"]:
                arguments = arguments[:-1] + tail[1:]
        if not full and len(arguments) == len(inputs) + len(outputs):
            # A session takes a full claim in logical order, even when the
            # program supplied an input tuple followed by an output tuple.
            ordered = [None] * len(arguments)
            for port, value in zip(inputs + outputs, arguments):
                ordered[port] = value
            arguments = ordered
        # A session confirms a closed claim without sending its outputs back.
        self.outputs = [arguments[i] for i in outputs] if len(arguments) == len(inputs) + len(outputs) else []
        self.command = f"(ask t ({' '.join([name, *arguments])}))"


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
    modes = ports(found)
    questions = [Question(form, modes) for form in found if form.startswith("(query ")]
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
