#!/usr/bin/env python3
"""Check numerical reuse, proof relevance and isolation of bundled candidates."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path

from cetta import Engine, Symbol as S
from cetta.conversion import EquationContract
from check_lean_equation_plan import doc, programs, unary

EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/contract_reuse.metta"
YES = "ContractTranslated"
NO = "Incompatible"
MISS = "Unresolved"
OUT = "Outside"


def setup(engine):
    source = EXAMPLE.read_text().split("!(case (aff:contract")[0]
    want = [()] * 8 + [(S("Answers"), (unary(0),)), (S("Answers"), (unary(1),)), 7]
    if engine.run(source).to_python() != want:
        raise AssertionError("running module pair")
    article, = engine.eval("(aff:contract-article &old 42 (aff:plan &plan) &m zero &post)").to_python()
    return article


def generate(e, text, fixed):
    rows = e.run(f"""!(bind! &trial (eqs:install (quote {text})))
        !(bind! &attempt (aff:prepare &trial {fixed}))
        !(aff:contract-article &trial {fixed} (aff:plan &attempt) &m zero &post)""").to_python()
    if rows[:2] != [(), ()] or len(rows) != 3:
        raise AssertionError((text, rows))
    return rows[2]


def alternatives(e):
    # Direct recursive evaluation is independent of the register loop.
    for i, (text, reference) in enumerate(programs()):
        x = i // 2 % 3
        packet = generate(e, text, x)
        want = YES if all(reference(n, x) == n for n in range(7)) else NO
        yield "program", packet, want


def portfolio(e, count):
    # Distinct fixed arguments give distinct return instructions. Each
    # program's base ignores its argument and its step adds exactly one.
    text = doc("zero", "(succ (rec.mix $k $x))", False)
    return [generate(e, text, i) for i in range(count)]


def mixed(e, article):
    tag, old, fixed, plan, target, arg, pred = article
    yield "original", article, YES
    yield "wrong literal", (tag, old, fixed+1, plan, target, arg, pred), NO
    yield "lost entry", (tag, old, fixed, plan[1:], target, arg, pred), OUT
    yield "lost clause", (tag, old[:-1], fixed, plan, target, arg, pred), OUT
    yield from alternatives(e)
    yield "repeat", article, YES

def quote(e, t):
    x, = e.eval(f"(quote {t})").to_python()
    return x


def changes(e, article):
    tag, old, fixed, plan, target, arg, pred = article
    yield "original", article, YES

    def change(rows=target, at=arg, family=pred):
        return tag, old, fixed, plan, rows, at, family

    yield "wrong input", change(at=unary(1)), NO
    yield "integer in proof", change(at=0), OUT
    yield "no proof", change(target[:-1]), OUT
    yield "switched binder", change(family=quote(e, "(fn n Nat (fn y Nat (Id Nat n y)))")), MISS
    yield "self reference", change(family=quote(e,
        "(fn n Nat (fn y Nat (Id Nat y (Ref rec.plus n zero))))")), MISS
    yield "not a family", change(family=S("Nat")), MISS
    # This alternative proof is valid in its own module. A successful
    # admission must not be enough to answer a different question.
    rows, = e.eval("""(module:scoped (eqs:prove &doc unrelated
      (quote (Pi n Nat (Id Nat n n))) (quote (fn n (Refl n)))))""").to_python()
    if rows[:1] != (S("ScopedRecords"),):
        raise AssertionError(("expected an admitted theorem", rows))
    yield "unrelated", change(rows), MISS
    yield "its own question", change(rows, family=quote(e,
        "(fn n Nat (fn y Nat (Id Nat n n)))")), YES
    swapped = (*target[:2], target[3], target[2], *target[4:])
    yield "other clause order", change(swapped), YES
    yield "extra theorem", change((*target, target[-1])), OUT
    yield "extra context", change((*target[:-1], (target[-1][0], 1, target[-1][2]))), OUT
    # Change just the checked body. The kernel alone would still
    # admit this definition; it no longer follows the submitted clauses.
    forged = quote(e, "(Contextual 0 (: rec.plus (Definition (Pi Nat (Pi Nat Nat)) (Lam (Lam (idx 1))))))")
    yield "unrelated body", change((*target[:-2], forged, target[-1])), OUT
    # A true condition independent of the output must not excuse a
    # mismatch first visible at depth three. Establish the boundary on
    # the actual two modules, not on caller-supplied sample results.
    a = doc("$x", "(succ (succ (rec.mix $k (rec.mix $k $x))))", False)
    b = doc("$x", "(succ (succ (succ (succ (rec.mix $k zero)))))", False)
    proposal = generate(e, a, 2)
    if e.run(f"""!(bind! &late (eqs:prove (quote {b}) unrelated
            (quote (Pi n Nat (Id Nat n n))) (quote (fn n (Refl n)))))""").to_python() != [()]:
        raise AssertionError("declaration")
    for n, (left, right) in enumerate(((2, 2), (4, 4), (8, 8), (16, 12))):
        depth = "(succ " * n + "zero" + ")" * n
        first = e.eval(f"(aff:apply &attempt {n})").to_python()
        second = e.eval(f"(module:query &late (quote (rec.mix {depth} (succ (succ zero)))))").to_python()
        if first != [left] or second != [(S("Answers"), (unary(right),))]:
            raise AssertionError((n, first, second))
    new_rows, = e.eval("(module:scoped &late)").to_python()
    ignores = quote(e, "(fn n Nat (fn y Nat (Id Nat n n)))")
    yield "late mismatch", (*proposal[:4], new_rows, unary(2), ignores), NO
    yield "original again", article, YES


def check(host, engine, cases, shared):
    batch = [q for _, q, _ in cases]
    lines = [host._line(a) for a in batch]
    payload = host._input(batch, lines)
    if (len(payload.splitlines()) == 1) != shared:
        raise AssertionError("incorrect sharing decision")
    result, = host.verify(engine, batch).to_python()
    if result[:2] != (S("Audited"), "check"):
        raise AssertionError(str(result)[:180])
    for (name, _, want), line, receipt in zip(cases, lines, result[2], strict=True):
        expected = (S("Receipt"), hashlib.sha256(line.encode("ascii")).hexdigest(), S(want))
        if receipt != expected:
            raise AssertionError((name, receipt, expected))
    return result[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_equation_contract.lean"]
    with Engine(language="relay") as e:
        article = setup(e)
        host = EquationContract(e, command, "check", cwd=args.lean_project, timeout=180)
        cases = list(mixed(e, article))
        group = check(host, e, cases, True)
        controls = list(changes(e, article))
        separate = check(host, e, cases + controls, False)
        if separate[:len(group)] != group:
            raise AssertionError("sharing changed individual receipts")
        request = "(aff:contract host:equation-contract \"check\" &old 42 &m zero &post &plan)"
        yes = f"(case {request} (((Reviewed $id $hash $reuse) (aff:apply $reuse 10000)) ($other $other)))"
        if e.eval(yes).to_python() != [10000]:
            raise AssertionError("reviewed method did not run")
        proposals = "!(bind! &other " + EXAMPLE.read_text().split("!(bind! &other ", 1)[1]
        outcomes = e.run(proposals).to_python()
        term = (S("Pair"), (S("Refl"), unary(4)), (S("Ref"), S("right-zero"), unary(4)))
        if outcomes != [(), (), (12, S("Incompatible"), 12),
                        (S("Explained"), 4, term), (), (), S("endpoints"),
                        (), (S("NeedSuccessors"), 8), (S("Rebuilt"), term),
                        S("NotWitnessed"), S("BadArgument")]:
            raise AssertionError(("live portfolio", outcomes))
        answer = '(aff:answer host:equation-contract "check" &old 42 &m zero &post &plan 4)'
        if e.run(f"!(bind! &saved {answer})").to_python() != [()]:
            raise AssertionError("retain a reviewed calculation")
        calls = host.invocations
        host.withdraw()
        if e.eval(yes).to_python() != [(S("NotReviewed"), S("Unavailable"))]:
            raise AssertionError("reviewer withdrawal")
        e.eval("(let (EquationMethod $s $h) &plan (add-atom $s (quote (= (scan-nat $a $b $c $d) -42))))")
        if e.eval(yes).to_python() != [(S("NotReviewed"), S("Changed"))]:
            raise AssertionError("changed method")
        if e.eval("(aff:apply &plan 7)").to_python() != [S("Changed")]:
            raise AssertionError("stale working Space")
        if e.eval("(aff:explain &saved 7)").to_python() != [(S("NeedSuccessors"), 8)]:
            raise AssertionError("materialization budget")
        witness, = e.eval("(aff:explain &saved 8)").to_python()
        if witness[:2] != (S("Witness"), term) or host.invocations != calls:
            raise AssertionError("historical explanation consulted current method or reviewer")
        lie, = e.eval("""(let (Conclusion $y $history $q) &saved
                         (aff:explain (Conclusion 3 $history $q) 8))""").to_python()
        if lie[0] != S("NotWitnessed"):
            raise AssertionError("an old receipt justified a different answer")
        print("PASS:", len(group), "paired reviews,", len(controls), "controls,",
              dict(Counter(v for _, _, v in cases + controls)), "live use, edit and withdrawal")


if __name__ == "__main__":
    main()
