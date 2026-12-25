#!/usr/bin/env python3
"""Compare the mathematical checker and Relay's live application judgments.

Feed the output of scripts/relay_typing_articles.lean on standard input.
Only run local test data. These packets are embedded into source terms.
"""
import argparse
import sys
from pathlib import Path

from check_lean_beta import ROOT, execute

SETUP = """
!(import-as! &self inference il)
!(import! &self typing)
!(bind! &given (quote ((Given prove (fn x Nat (Refl x)) (Pi x Nat (Id Nat x x)))
                    (Given next (fn x Nat (succ x)) (Pi x Nat Nat))
                    (Given first zero Nat))))
!(bind! &rules (typing:admit &given))
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve()
    signature = sys.stdin.readline().rstrip("\n")
    prefix = ["[()]"] * 4
    if execute(binary, SETUP + "!(inference:source &rules)") != prefix + [f"[{signature}]"]:
        raise AssertionError("different dependent declaration sets")
    seen = set()
    for line in sys.stdin:
        index, kind, expected, goal, tree = line.rstrip("\n").split("\t")
        size = int(index)
        if (size, kind) in seen or expected != ("true" if kind == "valid" else "false"):
            raise AssertionError((size, kind, expected))
        seen.add((size, kind))
        query = SETUP + f"!(inference:check &rules {goal} {tree})"
        if kind == "valid":
            arg, value = "zero", "zero"
            for _ in range(size):
                arg, value = f"(App (fn k Nat (succ k)) {arg})", f"(succ {value})"
            term = f"(App (fn y Nat (Refl y)) {arg})"
            query += f"""
            !(let (Article $x $type $proof) (typing:discover &given (quote {term}))
                  (il:term (quote (Has $x $type))))
            !(let (Article $x $type $proof) (typing:discover &given (quote {term}))
                  (il:proof $proof))
            !(type:normal {term})
            """
            want = prefix + [f"[(Accepted {3+2*size} {2+size})]", f"[{goal}]", f"[{tree}]",
                             f"[(Normal (Id Nat {value} {value}) (Refl {value}))]"]
            got = execute(binary, query)
            if got != want:
                raise AssertionError((size, kind, [i for i in range(len(want))
                                                   if got[i:i+1] != want[i:i+1]]))
        else:
            got = execute(binary, query)
            if len(got) != 5 or got[:4] != prefix or not got[4].startswith("[(Rejected "):
                raise AssertionError((size, kind, got))
    if seen != {(i, k) for i in range(12) for k in ("valid", "substitution", "premise", "goal")}:
        raise AssertionError("incomplete typed comparison")
    print("PASS: typed signature, 12 derived applications and reductions, 36 invalid variants")


if __name__ == "__main__":
    main()
