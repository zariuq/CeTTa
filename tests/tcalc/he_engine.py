#!/usr/bin/env python3
"""The engine for suites that were written for PeTTa, with HE in its place.

Such a suite names petta or no language. This program runs the same call in HE
and prints each answer on a line of its own, as PeTTa does. A call in another
language passes through unchanged. CETTA_ENGINE names the engine. Each call in
HE adds a line with its program to the file HE_CALLS."""

import ctypes
from contextlib import ExitStack
from itertools import count
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import NamedTemporaryFile

STRING = r'"(?:\\.|[^"\\])*"'
WORD = r'(?<![^\s()])(?:{})(?![^\s()])'


def as_he_reads(program):
    """PeTTa reads every $_ as a new variable, and true as the atom True."""
    # An authored $_2 may already bind the second wildcard's fallback.
    # Reserve every numbered spelling before choosing any fresh variable.
    taken = set(re.findall(r"\$_[0-9]+", program))
    fresh = (name for i in count(1) if (name := f"$_{i}") not in taken)

    def spell(match):
        word = match[0]
        return next(fresh) if word == "$_" else word.capitalize() if word in ("true", "false") else word
    return re.sub(rf'{STRING}|;[^\n]*|{WORD.format(r"[$]_|true|false")}', spell, program)


def as_petta_prints(answer):
    return re.sub(rf'{STRING}|{WORD.format("True|False")}', lambda m: m[0] if m[0][0] == '"' else m[0].lower(), answer)


def answers(line):
    """HE prints the answers of a query in one pair of brackets."""
    depth, start = 0, 1
    for token in re.finditer(rf"{STRING}|[(),]", line[:-1]):
        depth += (token[0] == "(") - (token[0] == ")")
        if token[0] == "," and not depth:
            yield line[start:token.start()].strip()
            start = token.end()
    yield line[start:-1].strip()


def end_with_parent():
    """A suite with a time limit of its own ends only this program."""
    ctypes.CDLL(None).prctl(1, signal.SIGKILL)  # PR_SET_PDEATHSIG


def main():
    with ExitStack() as temporary:
        return invoke(temporary)


def invoke(temporary):
    engine, arguments = os.environ["CETTA_ENGINE"], sys.argv[1:]
    if "--lang" not in arguments:
        arguments = ["--lang", "he", *arguments]
    elif arguments[arguments.index("--lang") + 1] == "petta":
        arguments[arguments.index("--lang") + 1] = "he"
    else:
        os.execv(engine, [engine, *arguments])
    imports = 0
    for i, argument in enumerate(arguments):
        inline = arguments[i - 1] == "-e"
        if inline or argument.endswith(".metta"):
            program = argument if inline else Path(argument).read_text()
            imports += len(re.findall(r"^!\(import! ", program, re.M))
            changed = as_he_reads(program)
            if inline:
                arguments[i] = changed
            elif changed != program:
                # Preserve relative imports without overwriting another invocation's source.
                copy = temporary.enter_context(NamedTemporaryFile(
                    mode="w", encoding="utf-8", dir=Path(argument).parent, suffix=".he.metta"))
                copy.write(changed)
                copy.flush()
                arguments[i] = copy.name
    with open(os.environ["HE_CALLS"], "a") as calls:
        print("-e" if "-e" in arguments else arguments[-1], file=calls)
    result = subprocess.run([engine, *arguments], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            encoding="utf-8", errors="replace", preexec_fn=end_with_parent)
    for line in result.stdout.splitlines():
        if not (line.startswith("[") and line.endswith("]")):
            print(line)
        elif imports:  # an import answers true in PeTTa and () in HE
            imports -= 1
            print("true" if line == "[()]" else line[1:-1])
        else:
            for answer in answers(line):
                print(as_petta_prints(answer))
    return result.returncode if result.returncode >= 0 else 128 - result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
