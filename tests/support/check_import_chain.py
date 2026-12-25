#!/usr/bin/env python3
"""A program over a chain of imports: each module imports the one before it.

The last module has recursions of its own, and it reads the definitions and
declarations of the first.  Many ways of imports lead from the last module to
the first, because the list of a module holds the modules of its modules as
well.  An evaluation step that followed each way would need 2^40 visits here
and never end; one that reads each module once ends at once."""

import argparse
import os
import subprocess
import sys
import tempfile

MODULES = 40
SECONDS = 120
LAST = """(= (loop $n) (if (== $n 0) (f0 done) (loop (- $n 1))))
(= (walk $l $n) (case $n ((0 $l) ($m (let $r (f0 $m) (walk (Cons $r $l) (- $m 1)))))))
(= (size Nil) 0)
(= (size (Cons $x $r)) (+ 1 (size $r)))
"""


def write(folder, modules):
    for i in range(modules):
        with open(os.path.join(folder, f"chain{i}.metta"), "w") as out:
            if i:
                out.write(f"!(import! &self chain{i - 1})\n")
            out.write(f"(= (f{i} $x) (s{i} $x))\n(: k{i} T{i})\n")
            if i == modules - 1:
                out.write(LAST)
    path = os.path.join(folder, "main.metta")
    with open(path, "w") as out:
        out.write(f"!(import! &self chain{modules - 1})\n!(loop 20)\n!(size (walk Nil 20))\n"
                  f"!(f{modules - 1} 1)\n!(get-type k0)\n")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    binary = os.path.abspath(parser.parse_args().binary)
    answers = ["(s0 done)", "20", f"(s{MODULES - 1} 1)", "T0"]
    expected = {"he": ["[()]"] + [f"[{answer}]" for answer in answers],
                "petta": ["true"] + answers}
    with tempfile.TemporaryDirectory() as folder:
        path = write(folder, MODULES)
        for language, lines in expected.items():
            try:
                done = subprocess.run([binary, "--lang", language, path], cwd=folder,
                                      capture_output=True, text=True, timeout=SECONDS)
            except subprocess.TimeoutExpired:
                sys.exit(f"FAIL: {language} does not end over {MODULES} modules")
            if done.returncode or done.stdout.splitlines() != lines:
                sys.exit(f"FAIL: {language} answers {done.stdout!r} {done.stderr[-300:]!r}")
    print(f"PASS: a program over a chain of {MODULES} imports reads each module once (HE and PeTTa)")


if __name__ == "__main__":
    main()
