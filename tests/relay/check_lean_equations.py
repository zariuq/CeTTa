#!/usr/bin/env python3
"""Compare the two ordinary Relay clauses and emitted definition to Lean.

Supply the output of scripts/relay_equation_articles.lean on stdin.
This driver consumes only that local generator's programs.
"""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def numeral(n):
    return "(succ " * n + "zero" + ")" * n


def fixture(row, reverse):
    z, s, base, step, *samples = row.rstrip().split("\t")
    definitions = [f"(Record (= (rec.mix zero $x) {z}))",
                   f"(Record (= (rec.mix (succ $k) $x) {s}))"]
    if reverse:
        definitions.reverse()
    source = f"""
    !(import-as! &self equations eqs)
    !(bind! &clauses (quote (Source
       (Record (: rec.mix (Pi n Nat (Pi a Nat Nat))))
       {' '.join(definitions)})))
    !(eqs:elaborate &clauses)
    !(bind! &m (eqs:install &clauses))
    """
    compiled = ("(: rec.mix (Definition (Pi Nat (Pi Nat Nat)) "
                "(Lam (IndG Nat (Params) (Lam (Pi Nat Nat)) "
                f"(Cases (Case zero {base}) (Case succ {step})) (Indices) (idx 0)))))")
    expected = ["[()]", "[()]", "[" + compiled + "]", "[()]"]
    for sample in samples:
        a, b, answer = [numeral(int(s)) for s in sample.split(",")]
        for f in ("rec.mix", "Ref rec.mix"):
            source += f"!(module:query &m (quote ({f} {a} {b})))\n"
            expected.append(f"[(Answers ({answer}))]")
    return source, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve()
    rows = list(sys.stdin)
    queries = 0
    for row in rows:
        for reverse in (False, True):
            source, expected = fixture(row, reverse)
            run = subprocess.run([binary, "--lang", "relay", "-e", source], cwd=ROOT,
                                 capture_output=True, timeout=30, text=True)
            out = run.stdout.splitlines()
            if run.returncode or run.stderr or out != expected:
                raise AssertionError((row, reverse, run.returncode, run.stderr, out, expected))
            queries += len(expected) - 4
    if len(set(rows)) != 44 or queries != 1056:
        raise AssertionError((len(rows), queries))
    print("PASS: 44 recursive programs, both clause orders, 88 compiled bodies,"
          " 1056 live and checked answers")


if __name__ == "__main__":
    main()
