#!/usr/bin/env python3
"""Replay staged Relay programs, changing source and type independently."""
import argparse
from collections import Counter
from pathlib import Path

from cetta import Engine, Symbol
from cetta.conversion import Staging


def numeral(n):
    return "(succ "*n + "zero" + ")"*n


def examples():
    # Keep every position distinct, including the first variable at
    # arbitrary depth. A capture or reversal changes the proof endpoint.
    for width in range(1, 6):
        for selected in range(width):
            for start in range(3):
                fn = "".join(f"(fn x{i} Nat " for i in range(width))
                fn += f"(Refl x{selected})" + ")"*width
                args = " ".join(numeral(start+i) for i in range(width))
                yield fn, args, start+selected
    for n in range(7):
        # The second domain actually depends on the first input.
        x = numeral(n)
        yield "(fn n Nat (fn p (Id Nat n n) p))", f"{x} (Refl {x})", n
        yield "(fn n Nat (Refl n))", f"(App (fn y Nat y) {x})", n


def unary(n):
    x = Symbol("zero")
    for _ in range(n):
        x = (Symbol("succ"), x)
    return x


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_staging.lean"]
    checks = []
    with Engine(language="relay") as e:
        host = Staging(e, command, "tower", cwd=args.lean_project, timeout=180)
        e.import_("stage")
        for fn, raw, target in examples():
            work = f"(stage:build (quote {fn}) (quote ({raw})))"
            packet, = e.eval(f"(stage:article 0 128 {work})").to_python()
            observed = e.eval(f"(stage:run {work})").to_python()
            value = unary(target)
            T = (Symbol("Id"), Symbol("Nat"), value, value)
            answer = (Symbol("Refl"), value)
            if observed != [(Symbol("Normal"), T, answer)] or packet[-1] != T:
                raise AssertionError((fn, raw, observed, packet))
            tag, lv, fuel, u, tree, out, ty = packet
            if tag != Symbol("Stage") or out[0] != Symbol("quote"):
                raise AssertionError(packet)
            checks.append(("original", packet, "Established"))
            # A normal form is not the literal application we built.
            changed = (out[0], answer)
            checks.append(("reduced", (*packet[:5], changed, ty), "ChangedSource"))
            wrong = (Symbol("Id"), Symbol("Nat"), value, unary(target+1))
            checks.append(("endpoint", (*packet[:6], wrong), "Unresolved"))
            checks.append(("budget", (tag, lv, 0, u, tree, out, ty), "Unresolved"))
            # A bare free slot must not even reach the review service.
            captured = (tag, lv, fuel, u, (out[0], (Symbol("idx"), 0)), out, ty)
            before = host.invocations
            refusal, = host.verify(e, [captured]).to_python()
            if refusal[-1] != Symbol("IllScopedTerm") or host.invocations != before:
                raise AssertionError((captured, refusal))
            # Even a consistent change of both left and right sources
            # cannot make a mistaken second proof valid.
            if "(fn p (Id " in fn:
                q = (Symbol("Refl"), unary(target+1))
                bad_in = (tree[0], tree[1], (out[0], q))
                bad_out = (out[0], (out[1][0], out[1][1], q))
                checks.append(("proof", (tag, lv, fuel, u, bad_in, bad_out, ty), "Unresolved"))

        for doc, expected in (
                ("(Stage 0 64 0 (quote zero) (quote zero) Nat)", "Established"),
                ("(Stage 0 64 0 (quote zero) (quote zero) (Code Nat))", "Outside"),
                ("(Stage 0 64 0 (quote (fn x (Sort 0) x)) "
                 "(quote (fn x (Sort 0) x)) (Pi y Nat Nat))", "Unresolved"),
                ("(Stage 0 64 0 (quote (fn x Nat x)) "
                 "(quote (fn x (Sort 0) x)) (Pi y Nat Nat))", "ChangedSource"),
                ("(Stage 0 64 0 (quote (Ann Nat zero)) (quote (Ann Nat zero)) Nat)", "Outside"),
                ("(Stage 0 64 0 (quote (J Nat zero (fn y (fn p Nat)) zero zero (Refl zero))) "
                 "(quote (J Nat zero (fn y (fn p Nat)) zero zero (Refl zero))) Nat)", "Outside"),
                ("(Stage 0 64 0 (quote (Ref secret)) (quote (Ref secret)) Nat)", "Outside")):
            packet, = e.eval(f"(quote {doc})").to_python()
            checks.append(("boundary", packet, expected))

        batch = host.verify(e, [p for _, p, _ in checks]).to_python()[0]
        if batch[:2] != (Symbol("Audited"), "tower"):
            raise AssertionError(str(batch)[:160])
        for (category, packet, expected), entry in zip(checks, batch[2], strict=True):
            if entry[2] != Symbol(expected):
                raise AssertionError((category, packet, expected, entry))
        challenge = '(stage:review host:staging "tower" 0 128 (stage:build ' \
                    '(quote (fn n Nat (fn p (Id Nat n n) p))) (quote (zero (Refl zero)))))'
        adjudication, = e.eval(challenge).to_python()
        if adjudication[2][0][2] != Symbol("Established"):
            raise AssertionError(adjudication)
        host.withdraw()
        if e.eval(challenge).to_python() != [Symbol("Unavailable")]:
            raise AssertionError("reviewer withdrawal did not stop subsequent review")
    print("PASS staged applications:", len(checks), dict(Counter(s for _, _, s in checks)),
          "live dependent proof and withdrawal")


if __name__ == "__main__":
    main()
