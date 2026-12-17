#!/usr/bin/env python3
"""Compare last-candidate retirement with continued scanning after a successful match."""

from pathlib import Path
import argparse
import os
import re
import subprocess

REFERENCE = "CETTA_PETTA_MATCH_RETIRE_REFERENCE"

TICKS = """(= (ticks $s $n)
   (if (== $n 0)
       (match $s (clock $x) $x)
       (let* (($old (match $s (clock $j) $j))
              ($_ (remove-atom $s (clock $old)))
              ($new (+ $old 1))
              ($_ (add-atom $s (clock $new))))
          (ticks $s (- $n 1)))))
!(let $s (new-space) (let $_ (add-atom $s (clock 0)) (ticks $s 256)))
"""


def query(rows, body):
    init = " ".join(f"($_ (add-atom $s {row}))" for row in rows)
    return f"!(let* (($s (new-space)) {init}) {body})"


def cases():
    rows = ["(rec a)", "(rec a)", "(rec b)"]
    yield "equal occurrences", query(rows, "(collapse (match $s (rec $x) $x))")
    yield "branch fails", query(rows, """(collapse
         (let $side (superpose (left right))
           (let $x (match $s (rec $y) $y)
             (if (== $x b) (empty) (result $side $x)))))""")
    yield "body choices", query(rows, """(collapse
         (match $s (rec $x) (superpose ((one $x) (two $x)))))""")
    yield "live edit", query(["(rec a)", "(rec b)"], """(let $first
         (collapse (match $s (rec $x)
            (if (== $x a)
                (let* (($_ (remove-atom $s (rec b))) ($_ (add-atom $s (rec c)))) $x)
                $x)))
         (before-after $first (collapse (match $s (rec $y) $y))))""")
    yield "later leg", query(rows + ["(tag b last)", "(tag a first)"], """(collapse
         (match $s (, (rec $x) (tag $x $y)) (pair $x $y)))""")
    yield "keep bindings", query(["(rec (pair a b))"], """(match $s (rec $x)
        (let $_ (remove-atom $s (rec $x)) (kept $x (collapse (match $s (rec $y) $y)))))""")
    yield "nested", query(["(rec a)", "(rec b)"], """(collapse
         (match $s (rec $x) (match $s (rec $y) (pair $x $y))))""")

EXPECTED = {
    "equal occurrences": "(a a b)",
    "branch fails": "((result left a) (result left a) (result right a) (result right a))",
    "body choices": "((one a) (two a) (one a) (two a) (one b) (two b))",
    "live edit": "(before-after (a b) (a c))",
    "later leg": "((pair a first) (pair a first) (pair b last))",
    "keep bindings": "(kept (pair a b) ())",
    "nested": "((pair a a) (pair a b) (pair b a) (pair b b))",
}


def run(binary, profile, source, *, reference, stats, stress=False, fuel=None):
    cmd = [binary, "--lang", *profile]
    if stats:
        cmd.append("--emit-runtime-stats")
    if fuel is not None:
        cmd += ["--fuel", str(fuel)]
    # Isolate the ordinary machine even on queries admitting the open tier.
    env = dict(os.environ, CETTA_OPEN_EQUATIONS_REFERENCE="1")
    env[REFERENCE] = "1" if reference else "0"
    if stress:
        env["CETTA_PETTA_COLLECT_STRESS"] = "1"
    result = subprocess.run(cmd + ["-e", source], capture_output=True, text=True,
                            timeout=45, env=env)
    depth = re.search(r"^runtime-counter petta-choice-depth-peak (\d+)$", result.stderr, re.M)
    errors = re.sub(r"^runtime-counter .*\n", "", result.stderr, flags=re.M)
    return (result.returncode, result.stdout.strip(), errors), int(depth[1]) if depth else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    total = 0
    for profile in (["petta"], ["petta", "--profile", "extended"], ["petta@1.0.6"]):
        def compare(source, expected=None, **options):
            nonlocal total
            old, before = run(binary, profile, source, reference=True, stats=args.stats, **options)
            new, after = run(binary, profile, source, reference=False, stats=args.stats, **options)
            if new != old or (expected is not None and new != (0, expected, "")):
                raise AssertionError((profile, options, expected, old, new))
            total += 1
            return before, after

        for name, source in cases():
            for stress in (False, True):
                compare(source, EXPECTED[name], stress=stress)
        before, after = compare(TICKS, "256")
        if args.stats and (before is None or before < 256 or after != 1):
            raise AssertionError((profile, "pinned walk", before, after))
        for fuel in (1, 24, 128, 512):
            before, after = compare(TICKS, fuel=fuel)
            if args.stats and before != after:
                raise AssertionError((profile, "metered", fuel, before, after))
    print(f"PASS: {total} final match checks for edits, alternatives, bindings and fuel")


if __name__ == "__main__":
    main()
