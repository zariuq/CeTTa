#!/usr/bin/env python3
"""A function that asks a space gives what the match in it gives.

Random spaces of small facts, some of them twice, with numbers of two kinds, strings,
expressions and variables among them; functions that ask for one pattern, for the first
answer or whether there is one, use the answer in a let, a case or a condition, get the space
as an operand or hand it on; and edits between the calls.  Each program runs in PeTTa, HE or
Relay as it is, with native code from the first call on, once in slices of a few turns, and
with register code only.  The evaluator without any of them says what is right.

usage: check_questions.py CETTA [--programs N] [--seed S]"""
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
ROUTES = [{}, {"CETTA_PREPARED_PURE_NATIVE": "eager"},
          {"CETTA_PREPARED_PURE_NATIVE": "eager", "CETTA_PREPARED_PURE_SLICE": "3"},
          {"CETTA_PREPARED_PURE_NATIVE": "0"}]
WANTED = {"CETTA_PREPARED_PURE_REFERENCE": "1"}
FIRST = {"petta": "once", "relay": "work:once"}

PATTERNS = ["(row $k $x)", "(row $k $x)", "(row $x $k)", "(row $k 1)", "(row $k $k)",
            "(row $x $x)", "(row $k (p $x $y))", "(row (p $x $k) $y)", "(row $x (p $k $x))",
            "(row 1 $x)", "(row $k (p 1 $x))"]
ANSWERS = ["$x", "$x", "(got $x $k)", "(g $x)", "ok", "$k", "(if (== $x $k) same other)",
           "(+ $x 1)", "(row $x)"]
# What a function does in the end with two spaces that have changed places.
SPACES = ["(qs $t $k)", "(pair (qs $s $k) (qs $t $k))", "(pair (qs $t $k) (qs $s $k))", "(pat $t)", "(== $s $t)", "$s",
          "(let (row 1 $y) $t 5)", "(+ 1 (case $t (((row 2 $y) 7) ($_ 8))))"]


def program(rng, language):
    plain = rng.random() < 0.6
    variables = rng.random() < 0.12

    def value():
        if plain:
            return rng.choice(["1", "2", "3", "4", "a", "b", "c"])
        if rng.random() < 0.6:
            return rng.choice(["1", "2", "1.0", "2.0", "a", "b"])
        return rng.choice(["3", "2.5", '"a"', '"b"', "(p 1 a)", "(p 2 b)", "(p 1 1)",
                           "True", "-1", "(g 1)", "()", "(+ 1 1)"])

    def match(space="&self"):
        pattern, answer = rng.choice(PATTERNS), rng.choice(ANSWERS)
        if "$x" not in pattern:
            answer = rng.choice(["$k", "ok", "(g $k)"])
        # A sum of symbols ends a PeTTa program, and one of a variable waits in Relay.
        if "(+" in answer and (language == "petta" or (language == "relay" and variables)):
            answer = "$x"
        return f"(match {space} {pattern} {answer})"

    def asks(question):
        first = FIRST.get(language)
        way = rng.random()
        if way < 0.35:
            return question
        if way < 0.5 and first:
            return f"({first} {question})"
        if way < 0.7 and language == "relay":
            return rng.choice([f"(if (is-empty (collapse {question})) none some)",
                               f"(empty? (collapse {question}))"])
        if way < 0.62:
            return f"(if (== () (collapse {question})) none some)"
        if way < 0.7:
            return f"(== (collapse {question}) ())"
        if way < 0.82:
            return f"(let $v {question} (pair $v $k))"
        if way < 0.92:
            key = f"({first} {question})" if first and rng.random() < 0.6 else question
            return f"(case {key} ((Empty nothing) (1 one) ($v (found $v))))"
        return f"(let* (($v {question}) ($w (g $k))) (both $v $w))"

    pairs = [(value(), value()) for _ in range(rng.randint(0, 7))]
    facts = [f"(row {a} {b})" for a, b in pairs]
    if facts and rng.random() < 0.3:
        facts.append(rng.choice(facts))
    if variables:
        facts.append(rng.choice(["(row $x 1)", "(row 2 $y)", "(row $z $z)", "($h 1 2)",
                                 "(row 1 (p $w 1))"]))
    if rng.random() < 0.25:
        facts += ["(row 1)", "(row 1 2 3)", "(other 1 2)", "row", "5"]
    many = rng.random() < 0.2
    keys = [value() for _ in range(4)] + (["120", "159", "160"] if many else []) + ["zz"]

    lines = ["(= (g $a) (h $a))", "(= (pat (row $x $y)) (seen $x $y))"]
    lines += [f"(= (q{i} $k) {asks(match())})" for i in range(3)]
    lines += [f"(= (qs $s $k) {asks(match('$s'))})",
              "(= (thru $s $n $k) (if (== $n 0) (qs $s $k) (thru $s (- $n 1) $k)))",
              f"(= (turn $s $t $n $k) (if (== $n 0) {rng.choice(SPACES)} (turn $t $s (- $n 1) $k)))",
              "(= (own $k) (thru &self 2 $k))",
              "(= (again $n $k) (if (== $n 0) $k (again (- $n 1) (let $j (q0 $k) $k))))"]
    lines += facts
    if many:
        lines += [f"(row {i} {2 * i})" for i in range(100, 160)]
    lines.append("!(bind! &far (new-space))")
    lines += [f"!(add-atom &far (row {rng.choice(keys)} {value()}))" for _ in range(rng.randint(0, 4))]

    def ask(near=()):
        for key in [*near, *rng.sample(keys, 3)]:
            name = rng.choice(["q0", "q1", "q2", "qs &self", "qs &far", "thru &self 3",
                               "thru &far 40", "own", *[f"turn &self &far {rng.randint(0, 3)}"] * 2,
                               f"turn &far &self {rng.randint(0, 3)}"])
            call = f"({name} {key})" if rng.random() < 0.7 else f"(pair ({name} {key}))"
            if language == "petta":     # whose answers come in any order
                lines.append(f"!(msort (collapse {call}))")
            elif language == "he":
                lines.append(f"!(collapse {call})")
            else:                       # Relay prints of a collection only that it is one
                lines.extend([f"!(size (collapse {call}))", f"!{call}"])

    ask()
    for _ in range(rng.randint(1, 3)):
        a, b = rng.choice(keys), value()
        way = rng.random()
        if way < 0.4:
            lines.append(f"!(add-atom &self (row {a} {b}))")
        elif way < 0.8:
            a, b = rng.choice(pairs or [(a, b)])
            lines.append(f"!(remove-atom &self (row {a} {b}))")
        else:
            lines.append(f"!(add-atom &far (row {a} {b}))")
        ask((a, b))
    if rng.random() < 0.4:
        lines.append(f"!(collapse (again {rng.choice([6, 9])} {rng.choice(keys)}))")
    return "\n".join(lines) + "\n"


def run(cetta, language, path, route):
    result = subprocess.run([cetta, "--lang", language, path], env={**os.environ, **route},
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            errors="replace", timeout=HANGS)
    # What a variable is called says nothing, nor the number of a collection in Relay.
    said = re.sub(r"\$\w+(#\d+)?", "$", result.stdout)
    said = re.sub(r"(?<=\"tmetta-answers\" )\d+", "", said)
    return result.returncode, said, result.stderr


def check(job):
    cetta, work, language, seed = job
    path = os.path.join(work, f"{language}{seed}.metta")
    with open(path, "w") as out:
        out.write(program(random.Random(seed), language))
    wanted = run(cetta, language, path, WANTED)
    for route in ROUTES:
        got = run(cetta, language, path, route)
        if got != wanted:
            pairs = itertools.zip_longest(got[1].split("\n"), wanted[1].split("\n"))
            line, (is_, should) = next(((i, pair) for i, pair in enumerate(pairs, 1)
                                        if pair[0] != pair[1]), (0, (got[0::2], wanted[0::2])))
            return f"{language}, seed {seed}, {route or 'as it is'}, line {line}: {is_} for {should}"
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    parser.add_argument("--programs", type=int, default=150)
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    cetta = os.path.abspath(args.cetta)
    with tempfile.TemporaryDirectory() as work:
        jobs = [(cetta, work, ("petta", "he", "relay")[i % 3], args.seed + i)
                for i in range(args.programs)]
        with concurrent.futures.ThreadPoolExecutor(WORKERS) as pool:
            wrong = [found for found in pool.map(check, jobs) if found]
    if wrong:
        sys.exit("FAIL: a question to a space and the match in it differ:\n" + "\n".join(wrong[:8]))
    print(f"PASS: {len(jobs)} random programs ask spaces and answer as the evaluator does, "
          f"on {len(ROUTES)} routes")


if __name__ == "__main__":
    main()
