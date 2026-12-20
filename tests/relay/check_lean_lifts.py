#!/usr/bin/env python3
"""Compare the direct and explicit-lift interpretations on the same scoped source."""
import argparse
from itertools import product
from pathlib import Path

from cetta import Engine, Symbol as S
from cetta.conversion import KernelReview
from check_lean_kernel import ROOT, NO, OK, check, controls, tables
from check_lean_formation import quote


LIFT = "LiftTranslated"
MODE = S("KernelLift")


def matrix():
    with Engine(language="relay") as e:
        block, = e.eval("(type:declarations)").to_python()
        for i, j in product(range(4), repeat=2):
            small, large = f"(Sort {i})", f"(Sort {j})"
            raising = f"(Pi A {small} {large})"
            paths = f"(Pi A {small} (Pi B {small} (Pi p (Id {small} A B) (Id {large} A B))))"
            for label, term, typ in [
                ("type", "(fn A A)", raising),
                ("pair", "(fn A (fn x (Pair A x)))",
                 f"(Pi A {small} (Pi x A (Sigma B {large} B)))"),
                ("family", "(fn f f)", f"(Pi f (Pi n Nat {small}) (Pi n Nat {large}))"),
                ("sigma", "(fn z z)", f"(Pi z (Sigma A {small} A) (Sigma B {large} B))"),
                ("path", "(fn A (fn B (fn p p)))", paths),
                ("refl", "(fn A (Refl A))", f"(Pi A {small} (Id {large} A A))"),
            ]:
                candidate = quote(e, f"(Has {term} {typ})")
                result, = e.eval(f"(type:check {term} {typ})").to_python()
                if result[0] != S("Checked" if i <= j else "Rejected"):
                    raise AssertionError((label, i, j, result))
                yield f"{label} {i}/{j}", (MODE, block, candidate), LIFT if i <= j else NO

        for label, term, typ in [
            ("self", "(Sort 1)", "(Sort 1)"),
            ("domain", "(fn A (Sort 1) Nat)", "(Pi A (Sort 0) (Sort 1))"),
            ("moved-endpoint", "(fn A (fn B (fn p p)))",
             "(Pi A (Sort 0) (Pi B (Sort 0) (Pi p (Id (Sort 0) A B) (Id (Sort 1) A A))))"),
            ("counterfeit", "(fn A (fn B (fn p (Refl A))))",
             "(Pi A (Sort 0) (Pi B (Sort 0) (Pi p (Id (Sort 0) A B) (Id (Sort 1) A B))))"),
        ]:
            yield label, (MODE, block, quote(e, f"(Has {term} {typ})")), NO

        for i, j in product(range(4), repeat=2):
            yield f"sort {i}/{j}", (MODE, block, quote(e, f"(Has (Sort {i}) (Sort {j}))")), (
                LIFT if i < j else NO)
        e.load(ROOT / "examples/relay/path_transport.metta")
        paths = tuple(e.eval(name).to_python()[0] for name in ("&direct", "&other", "&agree"))
        yield "explicit-route-comparison", (MODE, block, *paths), LIFT
        yield "changed-route", (MODE, block, (*paths[2][:2], paths[1][-1])), NO

    with Engine(language="relay") as e:
        e.run("""(: Packed (Definition (Sort 2) (Sigma n Nat (Id Nat n n))))
        (: item (Definition (Ref Packed) (Pair zero (Refl zero))))
        (: fromItem (Definition Nat (Fst (Ref item))))
        (: Arrow (Definition (Sort 2) (Pi n Nat Nat)))
        (: next (Definition (Ref Arrow) (fn n (succ n))))
        (: Law (Definition (Sort 2) (Id Nat zero zero)))
        (: proof (Definition (Ref Law) (Refl zero)))""")
        block, = e.eval("(type:declarations)").to_python()
        for result in ("(succ zero)", "zero"):
            claim = quote(e, f"(Has (Refl {result}) (Id Nat (App (Ref next) (Ref fromItem)) {result}))")
            yield "introductions", (MODE, block, claim), NO if result == "zero" else LIFT


def live(reader, e):
    reader.install_display(e)
    results = e.load(ROOT / "examples/relay/universe_transfer.metta").to_python()
    if results[-2:] != [S(NO), S(LIFT)]:
        raise AssertionError(results[-2:])
    display, = e.eval("(host:relay-display "
                     "(cons-atom KernelLift (cons-atom (type:declarations) &claims)))").to_python()
    if display[:3] != (S("Display"), reader.authority, MODE):
        raise AssertionError(str(display)[:150])
    terms = {row[0]: row[2] for row in display[3] if len(row) == 3}
    if not ("Raise.{1} (Raise.{0}" in terms["Source.Family"] and
            "Path.rec" in terms["Source.wider"] and "Raise.up" in terms["Source.package"]):
        raise AssertionError(terms)
    if len(display[4]) != 2:
        raise AssertionError("incorrect target answers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_kernel.lean"]

    def review(engine):
        return KernelReview(engine, command, "kernel", cwd=args.lean_project, timeout=180)

    cases = list(matrix())
    with Engine(language="relay") as e:
        reader = review(e)
        print("PASS universe operations:", dict(check(reader, e, cases)), flush=True)
        other = [(label, (MODE, *a[1:]), LIFT if want == OK or label == "no-implicit-lift" else want)
                 for label, a, want in controls() if label != "escaped"]
        print("PASS boundary controls:", dict(check(reader, e, other)), flush=True)
        articles = [(i, (MODE, *t[1:]), LIFT) for i, t in enumerate(tables())]
        print("PASS lifted agents:", dict(check(reader, e, articles)), flush=True)
        live(reader, e)
    with Engine(language="relay") as e:
        reader = review(e)
        result = e.load(ROOT / "examples/relay/observation_table.metta").to_python()
        if result[-1] != S(LIFT):
            raise AssertionError(result[-1])
    print("PASS live inspection and compiled observation table")


if __name__ == "__main__":
    main()
