#!/usr/bin/env python3
"""Compare last-candidate retirement with continued scanning after a successful match."""

from pathlib import Path
import argparse
import os
import subprocess
import sys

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


def run(binary, profile, source, *, reference, stress=False, fuel=None):
    cmd = [binary, "--lang", *profile]
    if fuel is not None:
        cmd += ["--fuel", str(fuel)]
    # Isolate the ordinary machine even on queries admitting the open tier.
    env = dict(os.environ, CETTA_OPEN_EQUATIONS_REFERENCE="1")
    env[REFERENCE] = "1" if reference else "0"
    if stress:
        env["CETTA_PETTA_COLLECT_STRESS"] = "1"
    result = subprocess.run(cmd + ["-e", source], capture_output=True, text=True,
                            timeout=45, env=env)
    return result.returncode, result.stdout.strip(), result.stderr


def peak_kib(binary, profile, ticks):
    """Peak resident memory of the loop on the ordinary machine."""
    wrapper = Path(__file__).with_name("peak_rss.py")
    source = TICKS.replace("256", str(ticks))
    result = subprocess.run([sys.executable, wrapper, binary, "--lang", *profile, "-e", source],
                            capture_output=True, text=True, timeout=45,
                            env=dict(os.environ, CETTA_OPEN_EQUATIONS_REFERENCE="1"))
    if result.returncode or not result.stdout.startswith(f"{ticks}\n"):
        raise AssertionError((profile, ticks, result))
    return int(result.stdout.split()[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    total = 0
    for profile in (["petta"], ["petta", "--profile", "extended"], ["petta@1.0.6"]):
        def compare(source, expected=None, **options):
            nonlocal total
            old = run(binary, profile, source, reference=True, **options)
            new = run(binary, profile, source, reference=False, **options)
            if new != old or (expected is not None and new != (0, expected, "")):
                raise AssertionError((profile, options, expected, old, new))
            total += 1

        for name, source in cases():
            for stress in (False, True):
                compare(source, EXPECTED[name], stress=stress)
        compare(TICKS, "256")
        for fuel in (1, 24, 128, 512):
            compare(TICKS, fuel=fuel)
        # Each tick's match has one candidate, so no tick leaves anything behind.
        small, large = peak_kib(binary, profile, 256), peak_kib(binary, profile, 4096)
        if large - small > 64 * 1024:
            raise AssertionError((profile, "peak KiB at 256 and 4096 ticks", small, large))
    print(f"PASS: {total} final match checks for edits, alternatives, bindings, fuel and memory")


if __name__ == "__main__":
    main()
