#!/usr/bin/env python3
"""Compare typed conversion in native Relay and the cumulative Lean tower."""
import argparse
from collections import Counter
from pathlib import Path

from cetta import Engine, Symbol
from cetta.conversion import Conversion


def numeral(n):
    return "(succ "*n + "zero" + ")"*n


def examples():
    # Keep a family neutral: checking the nested occurrence actually
    # requires conversion, not reducing P to a constant function.
    for depth in range(5):
        d = "(Pi unused Nat "*depth + "Nat" + ")"*depth
        for binder, expanded, changed in [
            (f"(Pi n {d} Nat)", f"(fn z {d} (App f z))", f"(fn z {d} (succ (App f z)))"),
            (f"(Sigma n {d} Nat)", "(Pair (Fst f) (Snd f))", "(Pair (Fst f) (succ (Snd f)))")
        ]:
            base = f"(fn f {binder} f)"
            other = f"(fn f {binder} {expanded})"
            signature = f"(Pi f {binder} {binder})"
            yield signature, base, other, True
            yield signature, other, base, True
            yield signature, base, f"(fn f {binder} {changed})", False
            for index, valid in ((expanded, True), (changed, False)):
                family = f"(Pi i {binder} (Sort 0))"
                via = f"(Pi f {binder} (Pi P {family} (Pi v (App P f) (App P {index}))))"
                body = f"(fn f {binder} (fn P {family} (fn v (App P f) v)))"
                yield via, body, body, valid
    # Erasure would incorrectly make the wrong written domain pass.
    yield "(Pi n Nat Nat)", "(fn n Nat n)", "(fn n (Sort 0) n)", False
    for i in range(10):
        n = numeral(i)
        step = "(Case succ (fn a (fn ih (succ ih))))"
        base = "(Case zero zero)"
        cases = f"(Cases {base} {step})" if i % 2 else f"(Cases {step} {base})"
        rec = f"(IndG Nat (Params) (fn v Nat) {cases} (Indices) {n})"
        yield "Nat", rec, n, True
        yield "Nat", rec, f"(succ {n})", False
        yield f"(Id Nat {n} {n})", f"(Refl {n})", f"(Refl {n})", True
        yield f"(Id Nat {n} {n})", f"(Refl {n})", f"(Refl (succ {n}))", False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", type=Path, required=True)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_conversion.lean"]
    with Engine(language="relay") as engine:
        host = Conversion(engine, command, "tower", cwd=args.lean_project, timeout=180)
        articles, expected = [], []
        for T, x, y, equal in examples():
            native = engine.eval(f"(type:equal {T} {x} {y})").to_python()
            verdict = native[0][0]
            if verdict != Symbol("Equal" if equal else "Rejected"):
                raise AssertionError((T, x, y, verdict))
            packet = engine.eval(f"(quote (Compare 0 128 {T} {x} {y}))").to_python()[0]
            articles.append(packet)
            expected.append("Established" if equal else "Unresolved")
        bad = engine.eval("(quote (Compare 0 8 Nat (idx 0) zero))").to_python()[0]
        if bad[-1] != Symbol("IllScopedTerm"):
            raise AssertionError(bad)
        for s, result in (("(Compare 0 0 Nat zero zero)", "Unresolved"),
                          ("(Compare 0 64 Bool True True)", "Outside"),
                          ("(Compare 0 64 (Code Nat) (quote zero) (quote zero))", "Outside")):
            articles.append(engine.eval(f"(quote {s})").to_python()[0])
            expected.append(result)
        output = host.verify(engine, articles).to_python()[0]
        if output[:2] != (Symbol("Audited"), "tower") or len(output[2]) != len(articles):
            raise AssertionError(str(output)[:250])
        for i, (row, want) in enumerate(zip(output[2], expected)):
            if (row[-1] if isinstance(row, tuple) else row) != Symbol(want):
                raise AssertionError((i, want, row, articles[i]))
        print("PASS typed conversion:", len(articles), dict(Counter(expected)))


if __name__ == "__main__":
    main()
