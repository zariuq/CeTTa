#!/usr/bin/env python3
"""transform answers as its authored library does, and joins in linear time.

Usage: check_transform_step_paths.py CETTA_BINARY

A collected transform with reads only, a collected transform with takes, a
transform whose branches the caller continues one by one, and a collected
match of data give their expected answers, also with the full authored library
(lib_transform_swi).

A join on one key, by match and by a collected transform with reads only,
grows with the two relations and not with their pairs, whether no key or every
key is shared.  So do clauses asked by a closed literal, which each of them
meets in a variable and one of them fits; facts asked by two of their fields by
turns; atoms asked by three values of which only the last tells them apart; and
atoms counted by a pattern without variables.
"""
import os
import subprocess
import sys
import tempfile

from check_transform_stream_control import grows_linearly, observed

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
IMPORT = "!(import! &self (library lib_transform))\n"
SWI_IMPORT = "!(import! &self (library lib_transform_swi))\n"

PATHS = [
    ("template enters the current program", IMPORT +
     "!(bind! &s (new-space))\n"
     "!(add-atom &s (job 1))\n!(add-atom &s (job 1))\n"
     "!(let $y (transform &s (job $x) (tag $x))"
     " (let $_ (add-atom &self (= (tag $p) (changed $p))) $y))\n",
     "(tag 1)\n(changed 1)"),
    ("value arguments, independent choices and a function destination", IMPORT +
     "!(bind! &s (new-space))\n"
     "!(add-atom &s (p 2 3))\n!(add-atom &s (p 2 3))\n"
     "(= (wrap $x) (bucket $x))\n"
     "!(transform &s (p $x $y) (+ $x $y))\n"
     "!(transform &s (p $x $y) (f $x $y) wrap)\n"
     "!(sort-atom (collapse (transform &s (p $x $y)"
     " (r (superpose ($x $y)) (superpose ($x $y))))))\n",
     "5\n5\n(bucket (f 2 3))\n(bucket (f 2 3))\n"
     "((r 2 2) (r 2 2) (r 2 3) (r 2 3) (r 3 2) (r 3 2) (r 3 3) (r 3 3))"),
    ("reads only", IMPORT +
     "!(bind! &s (new-space))\n"
     "!(add-atom &s (p a 1))\n!(add-atom &s (p a 2))\n!(add-atom &s (q 1 x))\n"
     "!(sort-atom (collapse (transform &s (, (p a $n) (q $n $y)) (hit $n $y))))\n",
     "((hit 1 x))"),
    ("collected takes", IMPORT +
     "!(bind! &s (new-space))\n"
     "!(add-atom &s (job a))\n!(add-atom &s (job b))\n"
     "!(sort-atom (collapse (transform &s (take (job $j)) (done $j))))\n"
     "!(collapse (match &s (job $j) $j))\n",
     "((done a) (done b))\n()"),
    ("branches continued one by one", IMPORT +
     "!(bind! &s (new-space))\n"
     "!(add-atom &s (job a))\n"
     "!(transform &s (take (job $j)) (done $j))\n",
     "(done a)"),
    ("collected match", "!(bind! &s (new-space))\n"
     "!(add-atom &s (p a 1))\n!(add-atom &s (p a 2))\n!(add-atom &s (p b 3))\n"
     "!(sort-atom (collapse (match &s (p a $n) (got $n))))\n",
     "((got 1) (got 2))"),
]


def check_paths(binary, work):
    path = os.path.join(work, "path.metta")
    for name, source, expected in PATHS:
        for library in (IMPORT, SWI_IMPORT):
            program = source.replace(IMPORT, library)
            with open(path, "w") as f:
                f.write(program)
            answers = "\n".join(observed(subprocess.run(
                [binary, "--lang", "petta", path], cwd=ROOT, capture_output=True, text=True,
                timeout=300), program))
            if answers != expected:
                print(f"FAIL: {name}, {library.strip()}: answers {answers!r}, "
                      f"expected {expected!r}")
                return False
    return True


def join_program(op, n, shared):
    """(left K) and (right K) for N keys each, SHARED of them in common."""
    lines = ["!(bind! &f (new-space))\n"]
    lines += [f"!(add-atom &f (left {i}))\n!(add-atom &f (right {i + n - shared}))\n"
              for i in range(n)]
    lines.append(f"!(size-atom (collapse ({op} &f (, (left $k) (right $k)) (both $k))))\n")
    return "".join(lines)


def clauses_asked(n):
    """N closed literals, each fitting one of N clauses that hold a variable:
    how many resolvents there are, and how many are of a literal and its own
    clause."""
    lines = ["!(bind! &f (new-space))\n!(bind! &g (new-space))\n"]
    lines += [f"!(add-atom &f (closed (p a{i} {i})))\n"
              f"!(add-atom &f (clause {i} (or (not (p a{i} $y)) (q $y))))\n" for i in range(n)]
    lines.append("!(collapse (transform &f (, (closed $l) (clause $c (or (not $l) $m)))"
                 " (resolvent $c $m) &g))\n"
                 "!(resolvents (size-atom (collapse (match &g $r $r)))"
                 " (size-atom (collapse (match &g (resolvent $c (q $c)) $c))))\n")
    return IMPORT + "".join(lines)


def asked_in_turn(n, atom, question):
    """The sum of QUESTION for the first eighth of N stored ATOMs."""
    return "".join(atom.format(i=i, j=n + i, k=2 * n + i) + "\n" for i in range(1, n + 1)) + (
        f"(= (ask $i $sum) (if (== $i 0) $sum (let* (($j (+ $i {n})) ($k (+ $j {n})))"
        f" (ask (- $i 1) (+ $sum {question})))))\n"
        f"!(ask {n // 8} 0)\n")


def two_fields(n):
    return asked_in_turn(n, "(fact {i} {j} {k})",
                         "(+ (match &self (fact $x $j $z) $x) (match &self (fact $x $y $k) $x))")


def last_value_tells(n):
    """The first value is every atom's, and the second meets a variable in each."""
    return asked_in_turn(n, "(two (at {i} 1) (at $z {k}))",
                         "(* 2 (match &self (two (at $x 1) (at here $k)) $x))")


def closed_counts(n):
    return asked_in_turn(n, "(fact $x (at {i}))",
                         "(size-atom (collapse (match &self (fact here (at $i)) found)))")


def check_growth(binary):
    for op in ("match", "transform"):
        for shared in (lambda n: 0, lambda n: n):
            grows_linearly(binary, lambda n: join_program(op, n, shared(n)), 1000,
                           lambda n: str(shared(n)))
    grows_linearly(binary, clauses_asked, 1000, lambda n: f"(resolvents {n} {n})")
    for asked in (two_fields, last_value_tells):
        grows_linearly(binary, asked, 1562, lambda n: str(n // 8 * (n // 8 + 1)))
    grows_linearly(binary, closed_counts, 1562, lambda n: str(n // 8))


def main():
    binary = os.path.abspath(sys.argv[1])
    with tempfile.TemporaryDirectory(prefix="cetta-transform-step-") as work:
        if not check_paths(binary, work):
            return 1
    if "--answers-only" not in sys.argv:
        check_growth(binary)
    print(f"PASS: transform answers on its {len(PATHS)} paths as its authored library "
          "does; collected joins, and questions that one of many atoms fits, grow "
          "with what is stored and asked and not with their product")
    return 0


if __name__ == "__main__":
    sys.exit(main())
