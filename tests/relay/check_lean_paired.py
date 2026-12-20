#!/usr/bin/env python3
"""Independent dependent-elimination checks for function and pair fields."""
import argparse
from pathlib import Path

from cetta import Engine, Symbol as S
from cetta.conversion import KernelReview
from check_lean_kernel import ROOT, NO, OK, check
from check_lean_formation import quote


PAIRS = ROOT / "examples/relay/paired_elimination.metta"


def numeral(n):
    return "(succ " * n + "zero" + ")" * n


def calculations(e):
    # The two sides of each request deliberately disagree.
    for k in range(5):
        old, fresh = numeral(k), numeral(k+1)
        reply = f"(fn p (Pair (noted Nat p p) (noted Nat {old} zero)))"
        survey = f"(Ref inquire Nat {fresh} (survey Nat {old} {reply}))"
        ty = f"(Sigma result Nat (Id Nat {fresh} {fresh}))"
        for value in (fresh, "zero"):
            answer = f"(Pair {value} (Refl {fresh}))"
            yield "horizon", quote(e, f"(Has (Refl {answer}) (Id {ty} {survey} {answer}))"), value == fresh

    # Later indices must still see the first component, not a child.
    level = "bare"
    for k in range(5):
        n = numeral(k)
        for value in (n, numeral(k+1)):
            yield "pair", quote(e, f"(Has (Refl {value}) (Id Nat (Ref measure {n} {level}) {value}))"), value == n
        level = f"(rise (Pair {n} {level}))"

    # An occurrence of Rose introduced by parameter substitution is not recursive.
    leaf = "(Ref countFirst (Rose Nat) (bud (Rose Nat) (bud Nat zero)))"
    yield "payload", quote(e, f"(Has (Refl zero) (Id Nat {leaf} zero))"), True
    tree = "(grove Nat (fn i (Pair (grove Nat (fn j (Pair (bud Nat j) (bud Nat i)))) (bud Nat i))))"
    for n in (1, 2):
        v = numeral(n)
        yield "side", quote(e, f"(Has (Refl {v}) (Id Nat (Ref countFirst Nat {tree}) {v}))"), n == 2


def cases():
    with Engine(language="relay") as e:
        e.load(ROOT / "examples/relay/inquiry.metta")
        whole, = e.eval("(type:declarations)").to_python()
        _, nat, inquiry, ask, level, measure, rose, count = whole
        for family, function in [(inquiry, ask), (level, measure), (rose, count)]:
            for rows in [(family,), (family, function)]:
                yield "admission", (S("Declarations"), nat, *rows), quote(e, "(Has zero Nat)"), True
        for label, claim, ok in calculations(e):
            yield label, whole, claim, ok

    source = PAIRS.read_text()
    swapped = source.replace("(Fst (App replies k))) (Snd (App replies k))",
                             "(Snd (App replies k))) (Fst (App replies k))")
    if swapped == source:
        raise AssertionError("reply swap not applied")
    for label, program in (("ordered", source), ("swapped", swapped)):
        with Engine(language="relay") as e:
            e.run(program)
            whole, = e.eval("(type:declarations)").to_python()
            claims, = e.eval("&answers").to_python()
            yield "admitted " + label, whole, quote(e, "(Has zero Nat)"), True
            for claim in claims:
                yield label, whole, claim, label == "ordered"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_kernel.lean"]
    corpus = list(cases())
    with Engine(language="relay") as e:
        reader = KernelReview(e, command, "kernel", cwd=args.lean_project, timeout=180)
        for tag, yes in [("Kernel", OK), ("KernelLift", "LiftTranslated")]:
            batch = [(label, (S(tag), block, claim), yes if ok else NO) for label, block, claim, ok in corpus]
            print("PASS", tag, dict(check(reader, e, batch)), flush=True)
        if e.load(PAIRS).to_python()[-1] != S(OK):
            raise AssertionError("live elimination check")


if __name__ == "__main__":
    main()
