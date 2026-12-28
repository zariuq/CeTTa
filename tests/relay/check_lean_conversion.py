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


def path_examples():
    # A transport is not just its method. All six fields, including
    # annotations on arguments erased by the computation, must check.
    motive = "(fn y (fn p Nat))"
    refl = "(Refl zero)"
    ok = f"(J Nat zero {motive} zero zero {refl})"
    yield "0 128", "Nat", ok, "zero", True
    for field, term in enumerate(("zero", "Nat", "(fn y (fn p (Sort 0)))",
                                  "Nat", "(succ zero)", "(Refl (succ zero))")):
        fields = ["Nat", "zero", motive, "zero", "zero", refl]
        fields[field] = term
        wrong = f"(J {' '.join(fields)})"
        yield "0 128", "Nat", wrong, "zero", False
        yield "0 128", "Nat", "zero", wrong, False
    for path, right in [("(Ann (Id Nat zero zero) (Refl zero))", True),
                        ("(Ann (Id Nat zero (succ zero)) (Refl zero))", False),
                        ("(App (fn p (Id Nat zero zero) p) (Refl zero))", True)]:
        yield "0 128", "Nat", f"(J Nat zero {motive} zero zero {path})", "zero", right

    # The endpoint and the evidence are distinct binders. A neutral
    # path cannot be thrown away, even if its motive is constant.
    ty = "(Pi n Nat (Pi q (Id Nat zero n) Nat))"
    stuck = f"(fn n (fn q (J Nat zero {motive} zero n q)))"
    yield "0 128", ty, stuck, stuck, True
    yield "0 128", ty, stuck, "(fn n (fn q zero))", False
    varying = "(fn y (fn p (Id (Id Nat zero y) p p)))"
    start = "(Refl (Refl zero))"
    yield "0 128", "(Id (Id Nat zero zero) (Refl zero) (Refl zero))", (
        f"(J Nat zero {varying} {start} zero {refl})"), start, True
    # Independent universes: the path itself can range over types,
    # and transporting a type requires a higher motive.
    yield "(Levels 128 0 1 0)", "Nat", (
        "(J (Sort 0) Nat (fn y (fn p y)) zero Nat (Refl Nat))"), "zero", True
    yield "(Levels 128 0 0 1)", "(Sort 0)", (
        f"(J Nat zero (fn y (fn p (Sort 0))) Nat zero {refl})"), "Nat", True
    narrow = "(Id (Sort 0) Nat Nat)"
    wide = "(Id (Sort 1) Nat Nat)"
    lifted = "(fn p (J (Sort 0) Nat (fn Y (fn q (Id (Sort 1) Nat Y))) (Refl Nat) Nat p))"
    yield "(Levels 128 0 1 2)", f"(Pi p {narrow} {wide})", lifted, lifted, True

    # Keep P unknown, so returning v at the new type needs eta.
    for A, eta, changed in [
        ("(Pi i Nat Nat)", "(fn i Nat (App f i))", "(fn i Nat (App f (succ i)))"),
        ("(Sigma i Nat Nat)", "(Pair (Fst f) (Snd f))", "(Pair (Fst f) (succ (Snd f)))")
    ]:
        fam = f"(Pi i {A} (Sort 0))"
        sig = f"(Pi f {A} (Pi P {fam} (Pi v (App P f) (App P {eta}))))"
        body = f"(fn f {A} (fn P {fam} (fn v (App P f) v)))"
        for end, valid in ((eta, True), (changed, False)):
            transport = f"(J {A} f (fn g (fn q (App P g))) v {end} (Refl f))"
            via = f"(fn f {A} (fn P {fam} (fn v (App P f) {transport})))"
            yield "0 128", sig, via, body, valid

    # Both eliminators can fire in a single proof, in either order.
    def fold(x):
        return ("(IndG Nat (Params) (fn v Nat) (Cases (Case zero zero) "
                f"(Case succ (fn a (fn ih (succ ih))))) (Indices) {x})")
    yield "0 128", "Nat", fold(ok), "zero", True
    yield "0 128", "Nat", f"(J Nat zero {motive} zero {fold('zero')} {refl})", "zero", True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", type=Path, required=True)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_conversion.lean"]
    with Engine(language="relay") as engine:
        host = Conversion(engine, command, "tower", cwd=args.lean_project, timeout=180)
        articles, expected = [], []
        base = [("0 128", *case) for case in examples()]
        for mode, T, x, y, equal in [*base, *path_examples()]:
            native = engine.eval(f"(type:equal {T} {x} {y})").to_python()
            verdict = native[0][0]
            if verdict != Symbol("Equal" if equal else "Rejected"):
                raise AssertionError((T, x, y, verdict))
            packet = engine.eval(f"(quote (Compare {mode} {T} {x} {y}))").to_python()[0]
            articles.append(packet)
            expected.append("Established" if equal else "Unresolved")
        # Widening a proof variable with no written transport is native
        # subsumption. Do not silently add it to the independent theory.
        raw = "(fn p (Id (Sort 0) Nat Nat) p)"
        T = "(Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat))"
        if engine.eval(f"(type:equal {T} {raw} {raw})").to_python()[0][0] != Symbol("Equal"):
            raise AssertionError("native carrier inclusion changed")
        articles.append(engine.eval(f"(quote (Compare (Levels 128 0 1 2) {T} {raw} {raw}))").to_python()[0])
        expected.append("Unresolved")
        bad = engine.eval("(quote (Compare 0 8 Nat (idx 0) zero))").to_python()[0]
        if bad[-1] != Symbol("IllScopedTerm"):
            raise AssertionError(bad)
        for s, result in (("(Compare 0 0 Nat zero zero)", "Unresolved"),
                          ("(Compare (Levels 128 0 1) Nat zero zero)", "Outside"),
                          ("(Compare 0 128 Nat (J Nat zero zero) zero)", "Outside"),
                          ("(Compare 0 128 Nat (J (Sort 0) Nat (fn y (fn p y)) zero Nat (Refl Nat)) zero)", "Unresolved"),
                          ("(Compare 0 128 (Sort 0) (J Nat zero (fn y (fn p (Sort 0))) Nat zero (Refl zero)) Nat)", "Unresolved"),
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
        # A live call must bind the native and independent answers to
        # this very question, even when the selected service goes away.
        call = ('(conversion:compare host:conversion "tower" (Levels 128 0 1 0) Nat '
                '(quote (J (Sort 0) Nat (fn y (fn p y)) zero Nat (Refl Nat))) zero)')
        live, = engine.eval(call).to_python()
        index = next(i for i, a in enumerate(articles)
                     if a[1] == (Symbol("Levels"), 128, 0, 1, 0))
        own = (Symbol("Equal"), Symbol("Nat"))
        review = (Symbol("Audited"), "tower", (output[2][index],))
        if live != (Symbol("Comparison"), own, review):
            raise AssertionError((live, review))
        calls = host.invocations
        for request, want in (("(Equal Nat)", "NotAComparison"),
                              ("(Compare 0 128 Nat $x $x)", "OpenQuery")):
            answer, = engine.eval(
                f'(conversion:submit host:conversion "tower" (quote {request}))').to_python()
            if answer != Symbol(want) or host.invocations != calls:
                raise AssertionError((request, answer, host.invocations))
        host.withdraw()
        closed, = engine.eval(call).to_python()
        if closed != (Symbol("Comparison"), own, Symbol("Unavailable")):
            raise AssertionError(closed)
        print("PASS typed conversion:", len(articles), dict(Counter(expected)),
              "live transport and withdrawal")


if __name__ == "__main__":
    main()
