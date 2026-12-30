#!/usr/bin/env python3
"""let, let* and case with patterns of random shape: names in front of
applications, calls inside patterns, and names that the value, an earlier let
or the caller's pattern binds. PeTTa compiles a function where it can, in two
ways, and evaluates it step by step otherwise. All of them answer alike, print
alike and end with an error in the same cases."""
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

SEEDS, FUNCTIONS = (1, 2, 3), 40
WAYS = {
    "as it comes": {},
    "without the first way of compiling": {"CETTA_PREPARED_PURE_REFERENCE": "1"},
    "step by step": {"CETTA_PREPARED_PURE_REFERENCE": "1", "CETTA_OPEN_EQUATIONS_REFERENCE": "1"},
}
CALLS, DATA = ["f", "g", "say", "pick", "same"], ["a", "b", "k", "pair"]
KNOWN = """(= (f $x) (made $x))
(= (g 1) one)
(= (g 2) two)
(= (say $x) (let $_ (println! (said $x)) $x))
(= (pick $x) (superpose ((one $x) (two $x))))
(= (same $x) $x)
"""


class Shapes:
    def __init__(self, seed):
        self.random = random.Random(seed)
        self.calls = self.random.choice([.15, .6])

    def one(self, things):
        return self.random.choice(things)

    def pattern(self, names, depth=3):
        kind = self.random.random()
        if depth == 0 or kind < .35:
            return self.one(names)
        if kind < .5:
            return self.one(DATA + ["1", "2", "()"])
        kind = self.random.random()
        head = (self.one(names) if kind < .35 else
                self.pattern(names, depth - 1) if kind < .7 else
                self.one(CALLS if self.random.random() < self.calls else DATA))
        return [head] + [self.pattern(names, depth - 1) for _ in range(self.one([0, 1, 1, 1, 2]))]

    def value(self, pattern, names):
        """Mostly a term that the pattern fits, with NAMES for its variables:
        a call in the pattern stands for its result."""
        if self.random.random() < .05:
            return self.one(DATA + CALLS + ["1", "2"])
        if isinstance(pattern, str):
            return names.get(pattern, pattern)
        head, *rest = [self.value(part, names) for part in pattern]
        if len(rest) == 1 and self.random.random() < .9:
            known = {"f": ["made", rest[0]], "g": {"1": "one", "2": "two"}.get(text(rest[0])),
                     "say": rest[0], "same": rest[0], "pick": [self.one(["one", "two"]), rest[0]]}
            if isinstance(head, str) and known.get(head):
                return known[head]
        return [head] + rest

    def written(self, value, names):
        """The value as a program can write it: some parts are calls that give
        them, some are names that a pattern may bind."""
        kind = self.random.random()
        if kind < .06:
            return self.one(names)
        if kind < .14:
            return [self.one(["same", "say"]), value]
        if not isinstance(value, list):
            return value
        if value[0] == "made" and len(value) == 2 and kind < .7:
            return [self.one(["f", "f", self.one(names)]), self.written(value[1], names)]
        return [self.written(part, names) for part in value]

    def output(self, names, depth=2):
        kind = self.random.random()
        if depth == 0 or kind < .5:
            return self.one(names)
        if kind < .6:
            return ["same", self.one(names)]
        head = "cons" if kind < .75 else self.one(DATA)
        return [head] + [self.output(names, depth - 1) for _ in range(2)]

    def function(self, name):
        """A function of $x, and two questions about it."""
        names = ["$p", "$q", "$r", "$s"][:self.one([2, 3, 4])]
        pattern = self.pattern(names)
        names = [n for n in names if n in text(pattern)] or ["$p"]
        out, name_bound = self.output(names), self.one(names)

        def fitting():
            values = {each: self.one(DATA + CALLS + ["1", "2", ["a", "1"], [["a", "1"], "b"], ["k"], "()"])
                      for each in names}
            return self.value(pattern, values)

        value = "$x" if self.random.random() < .6 else self.written(fitting(), names + ["$x"])
        body = self.one([
            ["let", pattern, value, out],
            ["let*", [[pattern, value], ["$z", name_bound]], ["got", "$z", out]],
            ["case", value, [[pattern, out], ["$other", ["none", "$other"]]]],
            ["let", name_bound, self.one(DATA + CALLS), ["let", pattern, value, out]],
            ["let", pattern, value, ["let", self.pattern(names, 2), self.output(names, 1), out]],
        ])
        for _ in range(2):
            call = [name, fitting() if value == "$x" else self.one(CALLS + ["1"])]
            wanted = self.one(DATA + CALLS + ["(a $w)", "(($m $w) $l)"])
            question = self.one([call, call, ["collapse", call], ["let", wanted, call, ["yes"]]])
            yield f"{KNOWN}(= ({name} $x) {text(body)})\n!{text(question)}\n"


def text(term):
    return term if isinstance(term, str) else "(" + " ".join(map(text, term)) + ")"


def run(cetta, program, way):
    # An error ends a program, so each question is a program of its own.
    with tempfile.TemporaryDirectory(prefix="cetta-let-") as directory:
        path = os.path.join(directory, "program.metta")
        with open(path, "w") as handle:
            handle.write(program)
        result = subprocess.run([cetta, "--lang", "petta", path], env={**os.environ, **way},
                                stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120)
    return result.stdout, result.returncode


def main():
    cetta = os.path.abspath(sys.argv[1])
    seeds = [int(seed) for seed in sys.argv[2:]] or SEEDS
    programs = [program for seed in seeds for shapes in [Shapes(seed)]
                for index in range(FUNCTIONS) for program in shapes.function(f"h{index}")]
    with ThreadPoolExecutor(4) as pool:
        results = [list(pool.map(lambda program: run(cetta, program, way), programs))
                   for way in WAYS.values()]
    differ = [case for case in zip(programs, *results) if len(set(case[1:])) > 1]
    for program, *answers in differ[:3]:
        print(program + "\n".join(f"  {way}: {answer}" for way, answer in zip(WAYS, answers)))
    if differ:
        sys.exit(f"FAIL: {len(differ)} of {len(programs)} questions about patterns differ")
    answered = sum(code == 0 and out.strip() not in ("", "()") for out, code in results[0])
    if answered < len(programs) // 3:
        sys.exit(f"FAIL: only {answered} of {len(programs)} questions have an answer")
    print(f"PASS: {len(programs)} questions about patterns answer alike in {len(WAYS)} ways")


if __name__ == "__main__":
    main()
