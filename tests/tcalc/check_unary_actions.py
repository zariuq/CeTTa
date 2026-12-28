#!/usr/bin/env python3
"""Compare unary constructor semantics with integer powers of an inverse.

The control example also checks every terminal bag on two stores. Expected
answer permutations are computed without executing Transform.
"""
from itertools import permutations, product
from pathlib import Path
import re
import subprocess
import sys


def wrap(steps, arg):
    for _ in range(abs(steps)):
        arg = f"({'@' if steps > 0 else '*'} {arg})"
    return arg


def forms(text):
    """The example uses bare words and parentheses exclusively."""
    stack = [[]]
    for token in re.findall(r"[()]|[^\s()]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            top = tuple(stack.pop())
            stack[-1].append(top)
        else:
            stack[-1].append(token)
    assert len(stack) == 1
    return tuple(stack[0])


def run(binary, file):
    actual = None
    for args in ([], ["--space-engine", "native"]):
        result = subprocess.run([binary, "--lang", "tcalc", *args, file],
                                check=True, capture_output=True, text=True)
        if result.stderr or "(finished true)" not in result.stdout or "(cycle false)" not in result.stdout:
            raise AssertionError((file.name, args, result.stdout[-400:], result.stderr[:400]))
        outputs = [line for line in result.stdout.splitlines() if line.startswith("(outcome")]
        if not outputs or (actual is not None and actual != outputs):
            raise AssertionError((file.name, actual, outputs))
        actual = outputs
    return actual


def evidence(binary, work):
    count = 0

    def check(program, answer):
        nonlocal count
        path = work / f"inverse-{count}.tcalc"
        path.write_text("(step one)\n(observe outcomes)\n" + program + "\n")
        results = run(binary, path)
        assert results == ["(outcome " + answer + ")"], (program, answer, results)
        count += 1

    # Every constructor is a bijection. In particular a pattern @X
    # can meet an atom without a matching outer tag.
    for left, right in product(range(-3, 4), repeat=2):
        check(f"(transform read (take (box {wrap(left, '$x')})) (make (found $x)))\n"
              f"(box {wrap(right, 'a')})", f"(found {wrap(right-left, 'a')})")
    for a, b in product(("@", "*"), ("@", "*")):
        val = "(pair a b)"
        check(f"(transform open (take (box $x)) (make (seen ({a} $x))))\n(box ({b} {val}))",
              f"(seen {val})" if a != b else f"(seen ({a} ({b} {val})))")
    check("(keep (@ (* a)) (* (@ b)) (* a b))", "(keep a b (* a b))")
    check("(keep (@ (* (x. (use x)))))", "(keep (x. (use x)))")
    check("(transform fire (take (k $f)) (make (* (@apply $f tiger))))\n(k (x. (@ (answer x))))",
          "(answer tiger)")
    check("(transform fire (take (k $f)) (make (seen (@apply $f (* ok)))))\n(k (x. (@ x)))",
          "(seen ok)")
    check("(transform open (take (box (w. (@ (@apply $x w))))) (make (got (@apply $x fresh))))\n"
          "(box (u. (f u)))", "(got (* (f fresh)))")
    check("(transform open (take (box (w. (@ $x)))) (make (got $x)))\n(box (u. (f u)))",
          "(box (u. (f u)))")
    check("(transform shared (take (box (@ $x) $x)) (make (got $x)))\n(box seed (* seed))", "(got (* seed))")
    check("(transform clash (take (box (@ $x) $x)) (make (got $x)))\n(box seed (@ seed))", "(box seed (@ seed))")
    check("(transform alias (take (box $x (@ $x))) (make (got $x)))\n(box (* seed) seed)", "(got (* seed))")
    check("(transform pick (take (@ $x)) (take tick) (make (got $x)))\n(msg seed)\ntick", "(got (* (msg seed)))")
    for sign, inv in (("@", "*"), ("*", "@")):
        # A true structural pair stays a pair, even across a print/read round trip.
        answer = f"(seen (\\{sign} ({inv} a)))"
        check(f"(transform data (take (head $h)) (make (seen ($h ({inv} a)))))\n(head {sign})", answer)
        check(answer, answer)
        check(f"(transform data (take (box ($h $x))) (make (seen $h $x)))\n(box ({sign} a))",
              f"(box ({sign} a))")
        check(f"(transform data (take (box ($h $x))) (make (seen $h $x)))\n(box (@tuple {sign} a))",
              f"(seen {sign} a)")
    return count


def list_of(items):
    result = "nil"
    for item in reversed(items):
        result = ("cons", item, result)
    return result


def control(binary, work):
    example = Path(__file__).resolve().parents[2] / "examples/transform_control.tcalc"
    header, start = example.read_text().split("(ev top start\n")
    program, k = start.strip().split("\n  (t. ")
    assert header.count("(transform ") == 13
    bits = ("heads", "tails")
    pairs = tuple(("pair", a, b) for a, b in product(bits, repeat=2))
    cases = [
        (program, {pairs}),
        (f"(all {program})", {(list_of(order),) for order in permutations(pairs)}),
        ("(all (let (all (call coin u)) (x. (let (call coin u) (y. (val (with y x)))))))",
         {(list_of([("with", bit, list_of(inner)) for bit in outer]),)
          for inner in permutations(bits) for outer in permutations(bits)}),
        ("(let (one (call coin u)) (x. (let (call coin u) (y. (val (pair x y))))))",
         {tuple(("pair", win, b) for b in bits) for win in bits}),
        ("(all (one (empty)))", {("nil",)}),
        ("(all (both (val a) (val a)))", {(list_of(["a", "a"]),)}),
        ("(one (both (empty) (val b)))", {("b",)}),
    ]
    for i, (expr, expected) in enumerate(cases):
        file = work / f"control-{i}.tcalc"
        file.write_text(header + "(ev top start\n  " + expr.strip() + "\n  (t. " + k + "\n")
        observed = set()
        for row in run(binary, file):
            state, = forms(row)
            assert all(x[0] in ("answer", "def", "open", "shut") for x in state[1:]), row
            observed.add(tuple(x[1] for x in state[1:] if x[0] == "answer"))
        assert observed == expected, (expr, observed, expected)
    return len(cases)


if __name__ == "__main__":
    executable, work = map(Path, sys.argv[1:])
    work.mkdir(exist_ok=True, parents=True)
    tested = evidence(executable.resolve(), work)
    programs = control(executable.resolve(), work)
    print(f"PASS: {tested} inverse and scope checks, {programs} branching programs, both stores")
