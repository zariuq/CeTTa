#!/usr/bin/env python3
"""Exercise HE return provenance for evaluated tuple arguments and fresh tails."""
import os
from pathlib import Path
import random
import subprocess
import sys


DEFINITIONS = """
(= (scan $key $xs)
   (if (== $xs ()) False
       (let ($x $rest) (decons-atom $xs)
          (if (== $x $key) True (scan $key $rest)))))
(= (sum-list $xs)
   (if (== $xs ()) 0
       (let ($x $rest) (decons-atom $xs) (+ $x (sum-list $rest)))))
(= (late $x) (9))
(= (project $xs) (let ($x $rest) (decons-atom $xs) $rest))
(: keep (-> Atom Atom))
(= (keep $x) $x)
(= (hold-rest $xs) (let ($x $rest) (decons-atom $xs) (keep $rest)))
(= (take-one $xs) (let ($x $rest) (decons-atom $xs) $x))
"""


def run(binary, profile, source, reference=False, fuel=None):
    env = dict(os.environ, CETTA_PREPARED_PURE_REFERENCE=str(int(reference)),
               CETTA_PREPARED_PURE_DEBUG=str(int(not reference)))
    args = [binary, "--lang", "he", *profile]
    if fuel is not None:
        args += ["--fuel", str(fuel)]
    r = subprocess.run([*args, "-e", DEFINITIONS + source], text=True,
                       capture_output=True, timeout=30, env=env)
    if r.returncode and fuel is None:
        raise AssertionError((profile, r.returncode, r.stdout[-120:], r.stderr[-300:]))
    return (r.returncode, r.stdout.splitlines()), r.stderr


def check(binary, profile):
    def compare(source, expected=None, fuel=None):
        actual, trace = run(binary, profile, source, fuel=fuel)
        reference, _ = run(binary, profile, source, True, fuel)
        if actual != reference or (expected is not None and actual[1] != expected):
            raise AssertionError((profile, source[:180], actual, reference, expected))
        return trace

    # A tuple of literals and a tuple containing a callable tail must never
    # collide in the cache, regardless of which one populated it first.
    for reverse in [False, True]:
        calls = [("(scan 9 (0 1 2))", "[False]"), ("(scan 9 (0 late 20))", "[True]")]
        calls = (calls[::-1] if reverse else calls) * 2
        trace = compare("".join("!" + q + "\n" for q, _ in calls), [a for _, a in calls])
        if "bodies lowered to register code" not in trace:
            raise AssertionError("no prepared computation")
        decline = "the HE marks of its answers are not decided call="
        if decline + "(scan 9 (0 late 20))" not in trace or decline + "(scan 9 (0 1 2))" in trace:
            raise AssertionError("lost distinction between executable and inert tails")

    compare("""!(project (0 late 20))
               !(hold-rest (0 late 20))
               !(project (1 2 3))
               !(scan "a" ("x" "a"))
               !(scan 3.5 (1 2 3.5))
               !(scan False (True False))
               !(take-one (3 4))""",
            ["[(9)]", "[(late 20)]", "[(2 3)]", "[True]", "[True]", "[True]", "[3]"])
    compare("!(take-one ())")
    compare("!(scan 9 (0 (late 20) 5))")
    compare("!(scan 2 ($x 2))")
    compare("!(sum-list (2 bad))")
    compare("""(= (same $xs) (let ($x $x) (decons-atom $xs) $x))
               !(same (1 1))""")
    compare("""(= (outer $x $xs) (let ($x $t) (decons-atom $xs) $t))
               !(outer 3 (2 3))""")
    compare("""!(scan 9 (0 1 2))
               !(add-atom &self (= (scan 9 (0 1 2)) extra))
               !(scan 9 (0 1 2))""")
    # A new equation can make the very same numeric tail executable.
    # An already evaluated tuple and a held argument retain their values.
    compare("""!(scan 9 (0 1 2))
               !(let $old (1 2)
                   (let $edit (add-atom &self (= (1 2) (9)))
                     (Pair $old (1 2))))
               !(scan 9 (0 1 2))
               !(project (0 1 2))
               !(hold-rest (0 1 2))
               !(collapse (1 2))
               !(remove-atom &self (= (1 2) (9)))
               !(scan 9 (0 1 2))
               !(1 2)""",
            ["[False]", "[(Pair (1 2) (9))]", "[True]", "[(9)]", "[(1 2)]",
             "[((9))]", "[()]", "[False]", "[(1 2)]"])
    for fuel in [2, 12, 1000]:
        compare("!(sum-list (1 2 3 4))", fuel=fuel)

    rng = random.Random(20261216)
    queries, answers = [], []
    for _ in range(48):
        data = [rng.randrange(-5, 6) for _ in range(rng.randrange(17))]
        key = rng.randrange(-6, 7)
        xs = "(" + " ".join(map(str, data)) + ")"
        queries.extend([f"!(scan {key} {xs})", f"!(sum-list {xs})"])
        answers.extend([f"[{key in data}]", f"[{sum(data)}]"])
    compare("\n".join(queries), answers)
    print("PASS HE tuple projection", *profile, "including live edits, aliases, fuel and 96 generated calls")


if __name__ == "__main__":
    for lane in [[], ["--profile", "extended"], ["--profile", "he-dtt"]]:
        check(str(Path(sys.argv[1]).absolute()), lane)
