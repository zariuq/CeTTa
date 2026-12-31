#!/usr/bin/env python3
"""A word on numbers gives the same in a compiled loop as the evaluator gives.

Random functions of one to three parameters: arithmetic, quotients and remainders, the
words of math and of the math library, comparisons, truth values, conditionals, values
with a name and terms that hold numbers; a loop that carries a number, one that carries
a list of them, and a recursion that waits for one.  Their arguments are small integers,
integers near the edges of a 64-bit word and floating-point numbers, so that a function
compiled for integers meets others.  And each word alone, on every pair of the numbers
where one behaves in its own way.  Each program runs in PeTTa, HE, HE's extended
profile or Relay, as it is, compiled at once, compiled with a pause after every few turns
and with a small heap, and as register code; each has to say what the evaluator says.

usage: check_number_words.py CETTA [--programs N] [--seed S]"""
import argparse
import concurrent.futures
import itertools
import os
import random
import re
import subprocess
import sys
import tempfile

WORKERS = int(os.environ.get("CETTA_SUITE_FIXTURE_JOBS") or min(6, os.cpu_count() or 1))
HANGS = 600     # seconds; the answers decide the test
LANES = {"petta": ["--lang", "petta"], "he": ["--lang", "he"],
         "he extended": ["--lang", "he", "--profile", "extended"], "relay": ["--lang", "relay"]}
ROUTES = [{}, {"CETTA_PREPARED_PURE_NATIVE": "eager"},
          {"CETTA_PREPARED_PURE_NATIVE": "eager", "CETTA_PREPARED_PURE_SLICE": "3"},
          {"CETTA_PREPARED_PURE_NATIVE": "0"}]
WANTED = {"CETTA_PREPARED_PURE_REFERENCE": "1"}
# An error is the last thing that a program says, but not one that stands in a term.
SHOWN = {"petta": "catch", "he": "collapse", "he extended": "collapse", "relay": "shown"}

INTEGERS = ["0", "1", "-1", "2", "-2", "3", "7", "-13", "100"]
EDGES = ["4611686018427387903", "4611686018427387904", "-4611686018427387904", "3037000500",
         "9223372036854775807", "-9223372036854775808", "-9223372036854775807"]
FLOATS = ["0.5", "-0.5", "1.0", "2.0", "-2.25", "0.0", "-0.0", "1.5", "2.5", "1e300", "7.0",
          "123456789012.75", "1e19"]
ONE = ["abs-math", "sqrt-math", "trunc-math", "ceil-math", "floor-math", "round-math",
       "sin-math", "cos-math", "tan-math", "asin-math", "acos-math", "atan-math"]
TWO = ["+", "-", "*", "/", "%", "/", "%", "pow-math", "log-math"]
LIBRARY_ONE = ["math:exp", "math:ln"]
LIBRARY_TWO = ["math:quot", "math:rem", "math:div", "math:mod", "math:floor-div",
               "math:floor-mod", "math:min", "math:max"]


class Numbers:
    def __init__(self, rng, lane):
        self.rng, self.lane, self.names = rng, lane, itertools.count()
        self.library = lane != "relay" and rng.random() < 0.4
        self.two = TWO + (["max", "min"] * 2 if lane == "petta" else []) + \
            (LIBRARY_TWO if self.library else [])
        self.one = ONE + (LIBRARY_ONE if self.library else [])

    def literal(self):
        way = self.rng.random()
        return self.rng.choice(INTEGERS if way < 0.7 else FLOATS if way < 0.95 else EDGES)

    def number(self, names, depth):
        rng = self.rng
        if depth <= 0 or rng.random() < 0.2:
            return rng.choice(names) if rng.random() < 0.75 else self.literal()
        way = rng.random()
        if way < 0.5:
            return f"({rng.choice(self.two)} {self.number(names, depth - 1)} {self.number(names, depth - 1)})"
        if way < 0.68:
            return f"({rng.choice(self.one)} {self.number(names, depth - 1)})"
        if way < 0.72 and self.library:
            return "(math:clamp %s)" % " ".join(self.number(names, depth - 1) for _ in range(3))
        if way < 0.88:
            return (f"(if {self.truth(names, depth - 1)} {self.number(names, depth - 1)}"
                    f" {self.number(names, depth - 1)})")
        name = f"$v{next(self.names)}"
        return f"(let {name} {self.number(names, depth - 1)} {self.number(names + [name, name], depth - 1)})"

    def truth(self, names, depth):
        rng = self.rng
        way = rng.random()
        if depth > 0 and way < 0.3 and self.lane != "relay":
            word = rng.choice(["and", "or", "not"])
            parts = 1 if word == "not" else 2
            return f"({word} {' '.join(self.truth(names, depth - 1) for _ in range(parts))})"
        if way < 0.4:
            return f"({rng.choice(['isnan-math', 'isinf-math'])} {self.number(names, depth)})"
        return (f"({rng.choice(['<', '>', '<=', '>=', '=='])} {self.number(names, depth)}"
                f" {self.number(names, depth)})")


def program(rng, lane):
    some = Numbers(rng, lane)
    lines = ["!(import! &self math)"] if some.library else []
    functions = []
    for k in range(rng.randint(2, 4)):
        names = ["$a", "$b", "$c"][:rng.randint(1, 3)]
        body = some.number(names, 3)
        if rng.random() < 0.2:
            body = f"(pair {body} {some.number(names, 2)})"
        lines.append(f"(= (f{k} {' '.join(names)}) {body})")
        functions.append((f"f{k}", len(names)))
    # What waits or has failed stands in the next turn's: so the sum is there once.
    step = f"({rng.choice(some.two)} $sum {some.number(['$n'], 2)})"
    if rng.random() < 0.4:
        step = f"({rng.choice(some.one)} {step})"
    lines += [f"(= (loop $n $sum) (if (== $n 0) $sum (loop (- $n 1) {step})))",
              f"(= (mk $n) (if (== $n 0) Nil (Cons {some.number(['$n'], 2)} (mk (- $n 1)))))",
              "(= (lit 0) zero)", "(= (lit 1) one)", "(= (lit $n) (other $n))",
              "(= (twin $x $x) same)", "(= (twin $x $y) (two $x $y))",
              f"(= (meets $a) (pair (lit {some.number(['$a'], 1)}) (twin $a {some.number(['$a'], 1)})))",
              f"(= (arms $a) (case {some.number(['$a'], 1)} ((0 zero) (2 two) ($x (other $x)))))",
              "(= (halves $n) (if (== $n 0) Nil (Cons (/ $n 7.0) (halves (- $n 1)))))",
              "(= (rev Nil $done) $done)",
              "(= (rev (Cons $x $rest) $done) (rev $rest (Cons $x $done)))",
              f"(= (sum Nil) {some.literal()})",
              f"(= (sum (Cons $x $rest)) (+ {some.number(['$x'], 1)} (sum $rest)))"]
    asks = []
    for name, count in functions:
        for _ in range(4):
            way = rng.random()
            pool = INTEGERS if way < 0.4 else FLOATS if way < 0.75 else INTEGERS + FLOATS + EDGES
            asks.append(f"({name} {' '.join(rng.choice(pool) for _ in range(count))})")
    asks += [f"(loop {rng.randint(0, 30)} {rng.choice(INTEGERS + FLOATS)})" for _ in range(2)]
    asks += [f"({name} {number})" for name in ("meets", "arms", "arms")
             for number in rng.sample(["0", "1", "2", "0.0", "1.0", "2.0", "-1", "0.5"], 5)]
    asks += [f"(rev (mk {rng.randint(0, 9)}) Nil)", f"(sum (mk {rng.randint(0, 60)}))",
             f"(sum (rev (mk {rng.randint(0, 40)}) Nil))"]
    if rng.random() < 0.1:      # more numbers than the first heap holds
        asks.append("(sum (rev (halves 3000) Nil))")
    return "\n".join(lines + [f"!({SHOWN[lane]} {ask})" for ask in asks]) + "\n"


def every_word(lane):
    """Each word on each pair of the numbers where one behaves in its own way, and == on
    each pair of values of all kinds."""
    whole = ["1", "0", "-1", "2", "-2", "7", "-7", "4611686018427387904", "-4611686018427387905",
             "9223372036854775807", "-9223372036854775808"]
    broken = ["0.5", "-0.5", "0.0", "-0.0", "2.0", "2.5", "-1.5", "1e19", "1e300"]
    library = lane != "relay"
    two = sorted(set(TWO)) + ["<", "<=", ">", ">=", "=="] + (["max", "min"] if lane == "petta" else []) + \
        (LIBRARY_TWO if library else [])
    one = ONE + ["isnan-math", "isinf-math"] + (LIBRARY_ONE if library else [])
    lines = ["!(import! &self math)"] if library else []
    pairs = [(a, b) for a in whole for b in whole] + \
        [pair for a in broken for b in whole[:7] + broken for pair in ((a, b), (b, a))]
    for k, word in enumerate(two):
        lines.append(f"(= (two{k} $a $b) ({word} $a $b))")
        lines += [f"(two{k} {a} {b})" for a, b in pairs]
    for k, tree in enumerate(["(+ (* 0.5 $a) $b)", "(- (* $a 1.5) (* $b (+ $a 0.25)))",
                              "(< (* 0.5 $a) (- $b 0.25))"]):
        lines.append(f"(= (tree{k} $a $b) {tree})")
        lines += [f"(tree{k} {a} {b})" for a, b in pairs]
    for k, word in enumerate(one):
        lines.append(f"(= (one{k} $a) ({word} $a))")
        lines += [f"(one{k} {a})" for a in whole + broken]
    values = ["1", "1.0", "0", "-0.0", "True", "False", "a", "b", "red", "blue", "()", "(p 1)", "(p 1.0)",
              "(p 2)", "(q 1)", "(p (p 1) a)", "(p (p 1) b)"]
    lines += ["(: red Color)", "(: blue Color)", "(= (equal $a $b) (== $a $b))",
              "(= (differ $a $b) (if (== $a $b) 0 1))"]
    lines += [f"({name} {a} {b})" for name in ("equal", "differ") for a in values for b in values]
    if library:
        lines.append("(= (three $a $b $c) (math:clamp $a $b $c))")
        lines += [f"(three {a} {b} {c})" for a in ("-2", "3") for b in ("1", "5") for c in whole[:7]]
    return "\n".join(line if line[0] == "!" or line.startswith(("(=", "(:")) else
                     f"!({SHOWN[lane]} {line})" for line in lines) + "\n"


def run(cetta, lane, path, route):
    result = subprocess.run([cetta, *LANES[lane], path], env={**os.environ, **route},
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            errors="replace", timeout=HANGS)
    # What a variable is called says nothing.
    return result.returncode, re.sub(r"\$\w+(#\d+)?", "$", result.stdout), result.stderr


def check(job):
    cetta, work, lane, seed = job
    path = os.path.join(work, f"{lane.replace(' ', '-')}{seed}.metta")
    with open(path, "w") as out:
        out.write(program(random.Random(seed), lane) if seed else every_word(lane))
    wanted = run(cetta, lane, path, WANTED)
    for route in ROUTES:
        got = run(cetta, lane, path, route)
        if got != wanted:
            pairs = itertools.zip_longest(got[1].split("\n"), wanted[1].split("\n"))
            line, (is_, should) = next(((i, pair) for i, pair in enumerate(pairs, 1)
                                        if pair[0] != pair[1]), (0, (got[0::2], wanted[0::2])))
            with open(path) as source:
                asked = [text for text in source if text.startswith("!") and "import!" not in text]
            return (f"{lane}, seed {seed}, {route or 'as it is'}, line {line}: {is_} for {should}\n  "
                    f"{asked[line - 1].strip() if 0 < line <= len(asked) else ''}")
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    parser.add_argument("--programs", type=int, default=160)
    parser.add_argument("--seed", type=int, default=1)
    options = parser.parse_args()
    lanes = list(LANES)
    with tempfile.TemporaryDirectory() as work:
        jobs = [(options.cetta, work, lane, 0) for lane in lanes]
        jobs += [(options.cetta, work, lanes[seed % len(lanes)], seed)
                 for seed in range(options.seed, options.seed + options.programs)]
        with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as pool:
            wrong = [said for said in pool.map(check, jobs) if said]
    if wrong:
        print("FAIL: a word on numbers gives something else than the evaluator says:")
        print("\n".join(wrong[:10]))
        return 1
    print(f"PASS: every word on numbers, alone and in {options.programs} random programs, answers "
          f"as the evaluator does, on {len(ROUTES)} routes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
