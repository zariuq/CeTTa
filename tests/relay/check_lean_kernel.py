#!/usr/bin/env python3
"""Replay source declarations and actual generated answers in a fresh typed target."""
import argparse
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path

from cetta import Engine, Symbol as S
from cetta.conversion import KernelReview, _wire
from check_agent_results import client
from check_lean_formation import quote


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/agent_results.metta"
OK = "KernelTranslated"
NO = "Unresolved"
OUT = "Outside"


def specification(e, name, safe):
    t = f"(Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) (Ref {name}))"
    return quote(e, t if safe else f"(Pi p {t} Void)")


def issued(e, name, safe):
    # The independent question must not come from the supplied type.
    verdict, = e.eval(
        f"(policy:audit Nat Action (quote (Ref rules)) (quote (Ref {name})))").to_python()
    tag, _, witness = verdict
    if tag != S("Found" if safe else "Excluded"):
        raise AssertionError((name, safe, tag))
    return S("Has"), witness, specification(e, name, safe)


def tables():
    example = EXAMPLE.read_text()
    for table in product(("draft", "revise", "send"), repeat=4):
        with Engine(language="relay") as e:
            # Put all common definitions before the table and client.
            e.import_("relay_vote_results")
            e.run(client(example, table))
            block, = e.eval("(type:declarations)").to_python()
            claim = issued(e, "ask-twice", "send" not in table)
            yield S("Kernel"), block, claim


def replace_row(block, name, new):
    index, = [i for i, row in enumerate(block[1:], 1) if row[1] == S(name)]
    return (*block[:index], new, *block[index+1:])


def rewrite(t, old, new):
    if t == old:
        return new
    return tuple(rewrite(v, old, new) for v in t) if isinstance(t, tuple) else t


def branch_controls(programs):
    # The first and last tables differ only after the common declarations.
    # Require the old answers at the new table and vice versa. A new
    # ill-typed declaration must affect its branch alone, even for an
    # earlier claim. Last try the original articles in reverse order.
    left, right = programs[0][1], programs[-1][1]
    kind, ds, proof = left
    _, other, refutation = right
    bad = (S(":"), S("invalid"), (S("Definition"), S("Nat"), S("Nat")))
    yield "original", left, OK
    yield "new-table", (kind, other, proof), NO
    yield "invalid-extension", (kind, (*ds, bad), proof), NO
    yield "old-table", (kind, ds, refutation), NO
    yield "refusal", right, OK
    yield "original-again", left, OK


def singleton_cases():
    with Engine(language="relay") as e:
        e.run("""(: Seal (Inductive 0 (Sort 0) (Constructors (only Seal))))
            (: Tag (Inductive 1 (Pi A (Sort 0) (Sort 0))
              (Constructors (unitTag (Pi A (Sort 0) (Tag A))))))""")
        block, = e.eval("(type:declarations)").to_python()
        for family, params, T, tag, point in [
            ("Seal", "(Params)", "Seal", "only", "only"),
            ("Tag", "(Params Nat)", "(Tag Nat)", "unitTag", "(unitTag Nat)"),
        ]:
            typ = f"(Pi x {T} (Id {T} x {point}))"
            explicit = f"(fn x (IndG {family} {params} (fn u (Id {T} u {point})) " \
                       f"(Cases (Case {tag} (Refl {point}))) (Indices) x))"
            for body, want in [("(fn x (Refl x))", NO), (explicit, OK)]:
                native, = e.eval(f"(type:check {body} {typ})").to_python()
                if native[0] != S("Checked" if want == OK else "Rejected"):
                    raise AssertionError((body, native))
                yield family, (S("Kernel"), block, quote(e, f"(Has {body} {typ})")), want


def method_witnesses():
    from check_lean_contract import setup
    from check_lean_equations import numeral

    with Engine(language="relay") as e:
        setup(e)
        _, (block,) = e.eval("(module:query &m (quote (type:declarations)))").to_python()[0]
        for n in (0, 1, 4, 8):
            y, = e.eval(f"(aff:apply &plan {n})").to_python()
            if y != n:
                raise AssertionError((n, y))
            i, j = numeral(n), numeral(y)
            result, = e.eval(f"(aff:witness &m zero &post {i} {j})").to_python()
            tag, term, _ = result
            if tag != S("Witness"):
                raise AssertionError(result)
            # Ignore the supplied type. Require exactly the predicted output
            # and the caller's independent equality, then perturb each.
            for first, last, expected in [(j, i, True), (numeral(y+1), i, False),
                                          (j, numeral(n+1), False)]:
                ty = quote(e, f"(Sigma p (Id Nat (Ref rec.plus {i} zero) {first}) (Id Nat {j} {last}))")
                for mode, ok in [("Kernel", OK), ("KernelLift", "LiftTranslated")]:
                    yield "method", (S(mode), block, (S("Has"), term, ty)), ok if expected else NO


def controls():
    yield from singleton_cases()
    k = S("Kernel")
    with Engine(language="relay") as e:
        e.import_(EXAMPLE)
        e.import_("relay_vote_results")
        block, = e.eval("(type:declarations)").to_python()
        draft = issued(e, "plan", True)
        denial = issued(e, "ask-twice", False)
        yield "together", (k, block, draft, denial), OK
        for claim, other in [(draft, "ask-twice"), (denial, "plan")]:
            wrong = (*claim[:2], specification(e, other, claim is draft))
            yield "different-question", (k, block, wrong), NO
            yield "unused-claim", (k, block, draft, wrong), NO
        old = (S("Ref"), S("both"), (S("App"), (S("idx"), 2), (S("idx"), 4)), (S("idx"), 0))
        changed = rewrite(block, old, (S("idx"), 0))
        if changed == block:
            raise AssertionError("gate mutation did not apply")
        # Even a claim unrelated to policy requires the signature to be admitted.
        simple = quote(e, "(Has zero Nat)")
        yield "missing-gate", (k, changed, simple), NO
        yield "restored", (k, block, draft), OK
        yield "order", (k, (block[0], block[1], *reversed(block[2:])), simple), NO
        yield "basis", (k, replace_row(block, "Nat", quote(e,
               "(: Nat (Inductive 0 (Sort 0) (Constructors (zero Nat))))")), simple), OUT
        small = block[:2]
        for label, term, verdict in [
            ("path", "(Has (fn p (Refl p)) (Pi p (Id Nat zero zero) (Id (Id Nat zero zero) p p)))", OK),
            ("irrelevance", "(Has (fn p (Refl p)) (Pi p (Id Nat zero zero) "
                            "(Id (Id Nat zero zero) p (Refl zero))))", NO),
            ("unit-no-eta", "(Has (fn x (Refl x)) (Pi x Unit (Id Unit x ())))", NO),
            ("unit-intro", "(Has (Refl ()) (Id Unit () ()))", OK),
            ("domain", "(Has (fn a (Sort 0) zero) (Pi a Nat Nat))", NO),
            ("unused", "(Has (App (fn a Nat zero) Nat) Nat)", NO),
            ("universe", "(Has (Sort 0) (Sort 0))", NO),
            ("pair", "(Has (Pair zero (Refl zero)) (Sigma n Nat (Id Nat n zero)))", OK),
            ("non-uniform", "(Has (Pair (succ zero) (Refl zero)) (Sigma n Nat (Id Nat n zero)))", NO),
            ("reordered", "(Has (IndG Nat (Params) (fn n Nat) "
                          "(Cases (Case succ (fn n (fn ih (succ ih)))) (Case zero zero)) "
                          "(Indices) (succ zero)) Nat)", OK),
            ("bad-label", "(Has (IndG Nat (Params) (fn n Nat) "
                          "(Cases (Case zero zero) (Case zero zero)) (Indices) zero) Nat)", OUT),
        ]:
            yield label, (k, small, quote(e, term)), verdict
        for kind in ("Definition", "Opaque"):
            ds = (*small, quote(e, f"(: n ({kind} Nat zero))"))
            yield kind, (k, ds, quote(e, "(Has (Refl zero) (Id Nat (Ref n) zero))")), (
                OK if kind == "Definition" else NO)
        if e.eval("(type:check Nat (Sort 1))").to_python()[0][0] != S("Checked"):
            raise AssertionError("native cumulativity control")
        yield "no-implicit-lift", (k, small, quote(e, "(Has Nat (Sort 1))")), NO
        yield "level-cost", (k, small, (S("Has"), (S("Sort"), 10**12), (S("Sort"), 10**12+1))), OUT
        yield "escaped", (k, small, (S("Has"), (S("idx"), 0), S("Nat"))), OUT
        yield "repeated", (k, block, denial, denial), OK


def check(reader, e, cases):
    result, = reader.verify(e, [a for _, a, _ in cases]).to_python()
    if result[:2] != (S("Audited"), reader.authority):
        raise AssertionError(str(result)[:140])
    for (label, article, want), receipt in zip(cases, result[2], strict=True):
        line = json.dumps(_wire(article), ensure_ascii=True, separators=(",", ":"))
        key = hashlib.sha256(line.encode("ascii")).hexdigest()
        if receipt != (S("Receipt"), key, S(want)):
            raise AssertionError((label, key, want, receipt))
    return Counter(v for _, _, v in cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_kernel.lean"]
    programs = [(i, request, OK) for i, request in enumerate(tables())]
    cases = list(controls())
    bad, = [a for name, a, _ in cases if name == "escaped"]
    with Engine(language="relay") as e:
        reader = KernelReview(e, command, "kernel", cwd=args.lean_project, timeout=180)
        rejected, = reader.verify(e, [bad]).to_python()
        if rejected[-1] != S("IllScopedTerm") or reader.invocations != 0:
            raise AssertionError("free index reached a host call")
        # Also exercise the actual receiver with the malformed wire value.
        if reader._check((bad,))[2][0][-1] != S(OUT):
            raise AssertionError("receiver accepted an out-of-scope term")
        print("PASS independent generated answers:", dict(check(reader, e, programs)))
        print("PASS mixed branches:", dict(check(reader, e, list(branch_controls(programs)))))
        ordinary = [c for c in cases if c[0] != "escaped"]
        print("PASS kernel controls:", dict(check(reader, e, ordinary)))
        print("PASS method witnesses:", dict(check(reader, e, list(method_witnesses()))))
        outcomes = e.load(EXAMPLE).to_python()
        if outcomes[-2:] != [
            (S("Reviewed"), (S("AllLocal"), S("plan")), S(OK)),
            (S("Reviewed"), (S("Refutation"), S("ask-twice")), S(OK)),
        ]:
            raise AssertionError(outcomes[-2:])
        reader.withdraw()
        if e.eval("(submit-plan plan)").to_python() != [S("Unavailable")]:
            raise AssertionError("withdrawn comparison service")


if __name__ == "__main__":
    main()
