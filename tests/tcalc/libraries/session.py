"""What the checks of libraries share. The terms of a library are entries of one table of a session, and its declarations
and proofs are commands of the session, each with the answer that it has to have."""
from collections import Counter
from pathlib import Path
import subprocess
import tempfile


class Refused(Exception):
    """What stands in a file is not what it has to be."""


class Table:
    """The terms of a library. Each is an entry once, however often it occurs, and has a number by which later entries
    and commands name it."""

    def __init__(self, name):
        self.name, self.number, self.new = name, {}, []

    def put(self, entry):
        """The number of this entry."""
        n = self.number.get(entry)
        if n is None:
            n = self.number[entry] = len(self.number) + 1
            self.new.append(entry)
        return n

    def of(self, n): return f"(of {self.name} {n})"

    def name_of_sort(self, i): return self.put(f'(name {i} "Sort")')

    def command(self):
        """The command that adds what is new since the last one, if there is anything."""
        if not self.new: return []
        first, entries, self.new = len(self.number) - len(self.new) + 1, " ".join(self.new), []
        return [f"(terms {self.name} {first} {entries})"]

    def constructor(self, head, count, sort):
        """The declaration of a constructor at all sorts @0 .. of this many names, which its SORT can mention."""
        if not count: return f'(result-sort "{head}" {self.of(sort)})'
        whole = self.put(f'(app "result" {sort})')
        for i in reversed(range(count)): whole = self.put(f'(app "Pi" "Sort" (abstract {self.name_of_sort(i)} {whole}))')
        return f'(telescope "{head}" {self.of(whole)})'


def for_all_sorts(count, judgment):
    """The statement that this judgment holds at all sorts @0 .. of this many names."""
    if not count: return judgment
    return "(sequent (context " + " ".join(f'(binding @{i} "Sort")' for i in range(count)) + f") {judgment})"


def outcome(answer):
    """The answer of a session in a word."""
    if answer.startswith("error: "): return "Error"
    words = answer.replace(")", " ").replace("(", " ").split()
    if words[0] == "line": return "none" if words[-1] == "none" else "line"
    return words[-1] if words[0] == "lemma" else words[1] if words[0] in ("asked", "proof") else words[0]


ACCEPTED = {"terms", "extended", "given", "answered", "checked", "line"}


def answers(runner, program, commands, budget):
    """What a session on the program, a file, answers to these commands, a line for each."""
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder) / "commands"
        with open(file, "w") as out: out.writelines(command + "\n" for command in commands)
        done = subprocess.run([runner, program, file, f"budget={budget}"], capture_output=True, text=True)
    lines = done.stdout.splitlines()
    if done.returncode == 2 and len(lines) == 1 < len(commands): raise Refused(f"the program is refused: {lines[0]}")
    if done.stderr or len(lines) != len(commands):
        raise SystemExit(f"FAIL: {len(lines)} answers to {len(commands)} commands, exit {done.returncode}: "
                         f"{done.stderr[-300:] or lines[-1:]}")
    return lines


def tally(pairs):
    """How often each outcome came for each kind of command."""
    return ", ".join(f"{n} {kind}: {got}" for (kind, got), n in sorted(Counter(pairs).items()))
