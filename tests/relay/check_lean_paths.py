#!/usr/bin/env python3
"""Replay explicit identity actions, including mixed recursion and transport."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path

from cetta import Engine, Symbol as S
from cetta.conversion import Formation
from check_lean_formation import quote
from check_explicit_paths import dependent_uses
from check_lean_induction import ROOT


def levels(n, u, v, fuel=384):
    return S("Levels"), fuel, n, u, v


def check(mode, *claims, block=(S("Declarations"),)):
    return S("Formation"), mode, block, *claims


def paths(e):
    def one(name):
        x, = e.eval(name).to_python()
        return x
    for i, j in product(range(4), repeat=2):
        lifted = one(f"(path:lift (quote (Sort {i})) (quote (Sort {j})))")
        if i > j:
            if lifted[:2] != (S("Rejected"), S("type-mismatch")):
                raise AssertionError(lifted)
            continue
        yield "exact-levels", check(levels(0, i+1, j+1), lifted), "Checked"
        yield "raise-carrier", check(levels(0, i, j+1), lifted), "Unresolved"
        yield "raise-motive", check(levels(0, i+1, j), lifted), "Unresolved"

    direct, via, proof = map(one, ("&direct", "&other", "&agree"))
    for c in [direct, via, proof]:
        yield "live", check(levels(0, 3, 3), c), "Checked"
    # A generated based comparison has the same result at the chosen
    # base as the polymorphic route law, with an independent typing check.
    generated = one("""(let* (((Has $f $Tf) &direct) ((Has $g $Tg) &other))
      (path:agree Nat (quote (App $f Nat)) (quote (App $g Nat))))""")
    if generated[0] != S("Has"):
        raise AssertionError(str(generated)[:240])
    yield "based-agreement", check(levels(0, 3, 3), generated), "Checked"
    changed = (S("Has"), (S("Refl"), S("Nat")), generated[2])
    yield "missing-path", check(levels(0, 3, 3), changed), "Unresolved"
    yield "exhausted", check(levels(0, 3, 3, 0), proof), "Unresolved"
    yield "negative-level", check(levels(0, -1, 3), proof), "Outside"
    # Refl is an introduction, not a variable with a fixed identity type.
    narrow = "(Id (Sort 0) Nat Nat)"
    wide = "(Id (Sort 1) Nat Nat)"
    yield "reintroduce", check(levels(0, 0, 0), quote(e, f"(Has (Refl Nat) {wide})")), "Checked"
    via_var = quote(e, f"(Has (fn p {narrow} p) (Pi p {narrow} {wide}))")
    yield "no-id-subtyping", check(levels(0, 4, 4), via_var), "Unresolved"
    native, = e.eval(f"(type:check (fn p {narrow} p) (Pi p {narrow} {wide}))").to_python()
    if native[0] != S("Checked"):
        raise AssertionError(("native inclusion boundary changed", native))

    # J reduces on Refl, but no premise may be dropped beforehand.
    for index, value in [(0, "zero"), (1, "(succ zero)")]:
        term = f"(J Nat zero (fn y Nat (fn p (Id Nat zero y) Nat)) zero {value} (Refl zero))"
        q = quote(e, f"(Has (Refl zero) (Id Nat {term} zero))")
        yield "endpoint", check(levels(0, 0, 0), q), "Checked" if not index else "Unresolved"
    bad = "(J Nat zero (fn y Nat (fn p (Id Nat y zero) Nat)) zero zero (Refl zero))"
    yield "bad-path-domain", check(levels(0, 0, 0), quote(e, f"(Has {bad} Nat)")), "Unresolved"


    # A copy by induction is not definitionally the identity at an
    # unknown input. The recursive proof uses J to lift the IH by succ.
    def copy(n):
        return ("(IndG Nat (Params) (fn k Nat) (Cases (Case zero zero) "
                f"(Case succ (fn k (fn ih (succ ih))))) (Indices) {n})")

    goal = f"(Pi n Nat (Id Nat {copy('n')} n))"
    step = (f"(J Nat {copy('k')} (fn y (fn p (Id Nat (succ {copy('k')}) (succ y)))) "
            f"(Refl (succ {copy('k')})) k ih)")
    body = (f"(fn n (IndG Nat (Params) (fn i (Id Nat {copy('i')} i)) "
            f"(Cases (Case zero (Refl zero)) (Case succ (fn k (fn ih {step})))) (Indices) n))")
    for tag, term, verdict in [("induction", body, "Checked"),
                               ("bad-step", body.replace(" k ih)", " k (Refl k))"), "Unresolved"),
                               ("not-definitional", "(fn n (Refl n))", "Unresolved")]:
        result, = e.eval(f"(type:check {term} {goal})").to_python()
        if result[0] != S("Checked" if verdict == "Checked" else "Rejected"):
            raise AssertionError((tag, result))
        yield tag, check(levels(0, 0, 0), quote(e, f"(Has {term} {goal})")), verdict

    e.eval("(import! &self identity (cong sym trans))")
    rows = one("(formation:source (quote (cong sym trans)))")
    if len(rows) != 4:
        raise AssertionError(rows)
    yield "library", check(levels(0, 0, 0), block=rows), "Formed"


def translations(e):
    e.eval("(import! &self judgment)")
    e.eval("(import-as! &self mathematics math)")
    e.eval("(bind! &m (math:freeze))")
    mode = levels(0, 4, 4)
    # A projection needs pair synthesis with a fresh slot. Its unused
    # field and all the outer variables of the second type still count.
    for term, ty, good in [
        ("(Fst (Pair zero (Refl zero)))", "Nat", True),
        ("(Fst (Pair zero (Ann Nat Nat)))", "Nat", False),
        ("(Snd (Pair (Ann Nat Nat) zero))", "Nat", False),
        ("(fn n Nat (Snd (Pair Nat (Refl n))))", "(Pi n Nat (Id Nat n n))", True),
        ("(fn n Nat (Snd (Pair Nat (Refl n))))", "(Pi n Nat (Id Nat n zero))", False),
    ]:
        native, = e.eval(f"(type:check {term} {ty})").to_python()
        if native[0] != S("Checked" if good else "Rejected"):
            raise AssertionError((term, ty, native))
        yield "project", check(mode, quote(e, f"(Has {term} {ty})")), "Checked" if good else "Unresolved"
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        for name, term, goal, count in dependent_uses(i, j):
            request = f"(Has {term} {goal})"
            original = quote(e, request)
            routes = e.eval(f"(judgment:translate &m (quote {request}) 500000)").to_python()
            if len(routes) != count:
                raise AssertionError((name, count, str(routes)[:240]))
            chosen, = e.eval(f"(judgment:translate-one &m (quote {request}) 500000)").to_python()
            if chosen[0] != S("Translation") or chosen[2:4] not in [route[2:4] for route in routes]:
                raise AssertionError((name, "unlicensed selection", str(chosen)[:160]))
            yield name + "-implicit", check(mode, original), "Unresolved"
            for route in routes:
                if route[0] != S("Translation") or route[2] != original:
                    raise AssertionError((name, str(route)[:240]))
                new = route[3]
                yield name, check(mode, new), "Checked"
                yield name + "-stale-goal", check(mode, (S("Has"), new[1], original[2])), "Unresolved"
                yield name + "-stale-term", check(mode, (S("Has"), original[1], new[2])), "Unresolved"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_formation.lean"]
    with Engine(language="relay") as e:
        reader = Formation(e, command, "formation", cwd=args.lean_project, timeout=180)
        seen = e.load(ROOT / "examples/relay/path_transport.metta").to_python()
        if seen[-1] != S("Checked"):
            raise AssertionError(seen)
        tests = [*paths(e), *translations(e)]
        result, = reader.verify(e, [case for _, case, _ in tests]).to_python()
        if result[:2] != (S("Audited"), "formation"):
            raise AssertionError(str(result)[:140])
        counts = Counter()
        for (label, case, want), receipt in zip(tests, result[2], strict=True):
            if label == "negative-level":
                if receipt != S("Outside"):
                    raise AssertionError((label, receipt))
            elif not isinstance(receipt, tuple) or receipt[-1] != S(want):
                raise AssertionError((label, want, receipt, str(case)[-260:]))
            counts[want] += 1
        print("PASS identity transport:", dict(counts), "and live route comparison")


if __name__ == "__main__":
    main()
