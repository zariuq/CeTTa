#!/usr/bin/env python3
"""A read gives the same answer whether a head's facts are atoms or a relation.

Relations take a head's facts from SPACE_DENSE_THRESHOLD facts on (or from
the first under CETTA_SPACE_DENSE=eager).  Each program below asks one
native reader shape one question, alone in its file, at one fact below the
threshold and at the threshold, under CETTA_SPACE_DENSE=off, the default
and eager; every run must answer the value computed here.

An ordered observer is a separate check: both readers must visit the
same first answer on a given layout, even across a later insertion.

And in PeTTa a head keeps its relation while its facts grow and are asked
by one column after the other.
"""
import os
import subprocess
import sys
import tempfile

THRESHOLD = 4096


def programs(n):
    """(name, facts, query, expected) for n facts."""
    vals = [f"(val {i})" for i in range(1, n + 1)]
    pairs = [f"(pair {i} {2 * i})" for i in range(1, n + 1)]
    edges = [f"(edge {i} {i + 1})" for i in range(n)]
    weights = [f"(weight {i + 1} {i})" for i in range(n)]
    nested = [f"(rel (n {i}) (n {i + 1}))" for i in range(n)]
    total = n * (n + 1) // 2
    # Joins sharing two variables are no chain: they take the moments route.
    lefts = [f"(left {i} {2 * i})" for i in range(1, n + 1)]
    rights = [f"(right {i} {2 * i} {i})" for i in range(1, n + 1)]
    # A product over a join: every value 1 but the last, 2, so a missed
    # relation (product = initial 1) differs from the answer.
    factors = [f"(factor {i + 1} {2 if i == n - 1 else 1})" for i in range(n)]
    return [
        ("sum-unary", vals, "!(foldall + (match &self (val $x) $x) 0)", str(total)),
        ("max-unary", vals, "!(foldall max (match &self (val $x) $x) 0)", str(n)),
        ("count-unary", vals, "!(foldall + (match &self (val $x) 1) 0)", str(n)),
        ("sum-binary-column", pairs, "!(foldall + (match &self (pair $a $b) $b) 0)",
         str(2 * total)),
        ("sum-join", edges + weights,
         "!(foldall + (match &self (, (edge $a $b) (weight $b $w)) $w) 0)",
         str(sum(range(n)))),
        ("count-join", edges + weights,
         "!(foldall + (match &self (, (edge $a $b) (weight $b $w)) 1) 0)", str(n)),
        ("count-two-hop-nested", nested,
         "!(foldall + (match &self (, (rel $a $b) (rel $b $c)) 1) 0)", str(n - 1)),
        ("collect-two-hop-nested", nested,
         "!(size-atom (collapse (match &self (, (rel $a $b) (rel $b $c)) $c)))", str(n - 1)),
        ("sum-join-two-shared", lefts + rights,
         "!(foldall + (match &self (, (left $a $b) (right $a $b $w)) $w) 0)", str(total)),
        ("product-join", edges + factors,
         "!(foldall * (match &self (, (edge $a $b) (factor $b $w)) $w) 1)", "2"),
        ("collect-unary", vals,
         "!(size-atom (collapse (match &self (val $x) $x)))", str(n)),
    ]


def check_first(binary, n):
    # A decoded read must not turn kept facts into ordinary occurrences.
    # The open row is appended after older occurrences but before kept facts.
    rows = (f"!(add-atom &rows (item {i} 2))" for i in range(n))
    source = "\n".join(["!(bind! &rows (new-space))", *rows,
                        f"(= (visit) (match &rows (item {n-1} $x) (+ $x 10)))",
                        "!(once (visit))", f"!(add-atom &rows ($rel {n-1} 7))",
                        "!(once (visit))", ""])
    expected = ["true"] * n + ["12", "true", "17" if n >= THRESHOLD else "12"]
    for decoded in ("0", "1"):
        env = dict(os.environ, CETTA_OEM_STORED_REFERENCE=decoded)
        env.pop("CETTA_SPACE_DENSE", None)
        got = subprocess.run([binary, "--lang", "petta", "/dev/stdin"], env=env,
                             input=source, capture_output=True, text=True, timeout=60, check=True)
        if got.stdout.splitlines() != expected:
            raise AssertionError((n, decoded, got.stdout.splitlines()[-3:], expected[-3:]))


def check_growing(binary):
    # The room of a table and of its columns has just doubled at the threshold.
    for columns in (2, 3):
        lines = ["!(bind! &rows (new-space))"]
        for i in range(THRESHOLD + 400):
            fact = [i % 97, i, i % 13][:columns]
            lines.append(f"!(add-atom &rows (owns {' '.join(map(str, fact))}))")
            for asked in range(columns) if i >= THRESHOLD and i % 20 == 0 else ():
                shape = [str(value) if at == asked else f"$v{at}" for at, value in enumerate(fact)]
                lines.append(f"!(match &rows (owns {' '.join(shape)}) found)")
        found = sum((i % 97 == j % 97) + (i == j) + (columns == 3 and i % 13 == j % 13)
                    for i in range(THRESHOLD + 400) if i >= THRESHOLD and i % 20 == 0 for j in range(i + 1))
        env = dict(os.environ, CETTA_SPACE_DENSE_TRACE="1")
        env.pop("CETTA_SPACE_DENSE", None)
        got = subprocess.run([binary, "--lang", "petta", "/dev/stdin"], env=env,
                             input="\n".join(lines) + "\n", capture_output=True, text=True, timeout=60, check=True)
        said = [line for line in got.stderr.splitlines() if " takes " in line or " gives " in line]
        if got.stdout.count("found") != found or len(said) != 1 or " takes " not in said[0]:
            raise AssertionError((columns, got.stdout.count("found"), found, said))


def main():
    binary = sys.argv[1]
    check_growing(binary)
    failures = 0
    runs = 0
    with tempfile.TemporaryDirectory(prefix="dense-transfer-") as work:
        for n in (THRESHOLD - 1, THRESHOLD):
            check_first(binary, n)
            for name, facts, query, expected in programs(n):
                path = os.path.join(work, f"{name}-{n}.metta")
                with open(path, "w") as out:
                    out.write("\n".join(facts) + "\n" + query + "\n")
                for mode in ("off", "", "eager"):
                    env = dict(os.environ)
                    env.pop("CETTA_SPACE_DENSE", None)
                    if mode:
                        env["CETTA_SPACE_DENSE"] = mode
                    got = subprocess.run([binary, "--lang", "petta", path], env=env,
                                         capture_output=True, text=True, timeout=600)
                    answer = got.stdout.strip()
                    runs += 1
                    if got.returncode != 0 or answer != expected:
                        failures += 1
                        print(f"FAIL: {name} at {n} facts, dense={mode or 'default'}: "
                              f"{answer!r}, expected {expected!r}")
    if failures:
        print(f"FAIL: {failures} of {runs} reads changed across the relation threshold")
        return 1
    print("PASS: stored and decoded first-answer reads agree across an append on each layout")
    print("PASS: a relation that grows and is asked by each column stays one")
    print(f"PASS: {runs} native reads answer alike as atoms and as relations, "
          f"at {THRESHOLD - 1} and {THRESHOLD} facts, dense off, default and eager")
    return 0


if __name__ == "__main__":
    sys.exit(main())
