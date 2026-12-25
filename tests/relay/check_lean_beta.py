#!/usr/bin/env python3
"""Read the output of scripts/relay_beta_articles.lean on stdin.

From the Mettapedia Lean project run lake env lean --run scripts/relay_beta_articles.lean.
The guest is authored independently in lib/relay_lambda.metta. Pass only
the output of the local test generator, not arbitrary Relay programs.
"""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def execute(binary, source):
    p = subprocess.run([binary, "--lang", "relay", "-e", source], cwd=ROOT,
                       capture_output=True, text=True, timeout=30)
    if p.returncode or p.stderr:
        raise AssertionError((p.returncode, p.stdout[-280:], p.stderr[-280:]))
    return p.stdout.splitlines()


def programs():
    # Build these with lexical names. A replacement named y can collide
    # with a written lambda binder, and x can occur below two binders.
    for body in ("(fn y x)", "(fn y y)", "(fn y (fn z x))",
                 "(fn y (App x y))", "(fn y (App y x))", "(App x x)", "x"):
        for arg in ("y", "a", "b"):
            source = f"(App (fn x {body}) {arg})"
            for steps in range(1, 5):
                yield source, steps
                source = f"(App (fn u u) {source})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve()
    module = """!(import-as! &self inference il) !(import! &self beta)
                !(import! &self beta (beta-theory walk-again)) !(bind! &lang (il:admit (beta-theory))) """
    opened = ["[()]"]*4
    want = sys.stdin.readline().rstrip("\n")
    got = execute(binary, module + "!(inference:source &lang)")
    if got != [*opened, "[" + want + "]"]:
        raise AssertionError(("different presentation", want[:100], str(got)[:100]))
    counts = Counter()
    proposals = iter(programs())
    for line in sys.stdin:
        tag, verdict, goal, article = line.rstrip("\n").split("\t")
        counts[tag, verdict] += 1
        check = f"!(inference:check &lang {goal} {article})"
        if verdict == "yes":
            source, steps = next(proposals)
            compare = f"""
            !(bind! &proof (beta:derive &lang walk-again {steps} (quote {source})))
            !(inference:conclusion &lang &proof)
            !(inference:article &proof)
            """
            got = execute(binary, module + check + compare)
            want = [*opened, f"[(Accepted {2*steps} {steps+1})]", "[()]",
                    "[" + goal + "]", "[" + article + "]"]
            if got != want:
                raise AssertionError((tag, source, got, want))
        else:
            got = execute(binary, module + check)
            if verdict != "no" or len(got) != 5 or got[:4] != opened or not (
                    got[4].startswith("[(Rejected ") and got[4].endswith(")]")):
                raise AssertionError((tag, verdict, got))
    if next(proposals, None) is not None or counts != {
            ("ok", "yes"): 84, ("arg", "no"): 21, ("subst", "no"): 21,
            ("order", "no"): 84, ("goal", "no"): 84}:
        raise AssertionError(counts)
    print("PASS: presentation, 84 generated articles, 210 invalid variants")


if __name__ == "__main__":
    main()
