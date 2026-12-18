#!/usr/bin/env python3
"""Replay linked equation plans from the live embedding, including revisions."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import random

from cetta import Engine, Symbol as S
from cetta.conversion import LinkedPlan
from check_lean_linked import HELPERS

EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/linked_review.metta"
YES, NO, OUT, MISS = "Established", "Rejected", "Outside", "Unresolved"


def slot(i):
    return S("Slot"), i


def put(i, op, x, y):
    return S("Set"), i, S(op), x, y


def block(deps, writes, out):
    return (S("IntegerMethod"), tuple(map(S, deps)),
            (S("Entry"), 1, 0, *writes, (S("Return"), out)))


def request(rows, fixed, code, name="rec.times"):
    return S("LinkedPlan"), rows, S(name), fixed, code


def generated(rows, seed=71, count=64):
    """The oracle sums the scalar weights. No test-point inference."""
    rng = random.Random(seed)
    for i in range(count):
        terms = [rng.randrange(8) for _ in range(2+i%8)]
        total = sum(terms)
        # Repeated overwrites and flipped operands. Do not write the
        # input until its last use. The answer is n * sum(terms).
        first = rng.randrange(2, 20)
        writes = [put(first, "*", terms[0], slot(0))]
        for j, k in enumerate(terms[1:], 1):
            factors = [slot(0), k]
            rng.shuffle(factors)
            dst = 0 if j+1 == len(terms) else 1
            writes.append(put(dst, "*", *factors))
            xs = [slot(dst), slot(first)]
            rng.shuffle(xs)
            writes.append(put(first, "+", *xs))
        method = block("+*", writes, slot(first))
        yield "changed schedule", request(rows, total, method), YES
        yield "wrong parameter", request(rows, total+1, method), NO
        writes[0] = put(first, "*", terms[0]+1, slot(0))
        yield "wrong literal", request(rows, total, block("+*", writes, slot(first))), NO
        yield "uninitialized", request(rows, total+1, block("+*", [
            put(21, "+", slot(21), 0), *writes], slot(first))), NO


def cases(rows, live, cancel):
    one = block("", [], slot(0))
    square = block("*", [put(0, "*", slot(0), slot(0))], slot(0))
    yield "actual", request(rows, 7, live), YES
    yield "identity", request(rows, 0, one, "rec.plus"), YES
    yield "same map", request(rows, 1, one), YES
    yield "overflow retry", request(rows, 1, cancel), YES
    yield "square", request(rows, 1, square), NO
    yield "wrong name", request(rows, 7, live, "rec.plus"), NO
    yield "absent", request(rows, 7, live, "rec.other"), OUT
    yield "missing dependency", request(rows, 7, (live[0], (), live[2])), OUT
    yield "extra dependency", request(rows, 7, (live[0], (S("+"), S("*")), live[2])), OUT
    yield "late suffix", request(rows, 7, (*live[:2], (*live[2], (S("Return"), 0)))), OUT
    yield "word limit", request(rows, 0, block("", [], 2**63)), OUT
    yield "unread", request(rows, 1, block("", [], slot(1))), NO
    yield "unsupported", request(rows, 1, block("-", [put(1, "-", slot(0), 0)], slot(1))), OUT
    # Deep sharing. The unbounded integer at the last square would need
    # more than 2**255 bits on input two. No submitted plan is run.
    squares = [put(1, "*", slot(0), slot(0))] + [put(1, "*", slot(1), slot(1))]*255
    zeroed = squares + [put(1, "*", slot(1), 0), put(0, "+", slot(0), slot(1))]
    yield "large dead product", request(rows, 1, block("*+", zeroed, slot(0))), YES
    yield "large live product", request(rows, 1, block("*", squares, slot(1))), NO
    yield from generated(rows)
    yield "repeat", request(rows, 7, live), YES


def revisions(engine, rows, live):
    def source(records):
        data, = engine.eval(f"(module:scoped (eqs:install (quote (Source {records}))))").to_python()
        if data[0] != S("ScopedRecords"):
            raise AssertionError(data)
        return data

    # Addition and multiplication straddle a unary definition and two
    # dependent results. Arithmetic can use neither as an extra axiom.
    proof = (EXAMPLE.parent / "returned_evidence.metta").read_text()
    setup = proof[proof.index("!(bind! &doc "):proof.index("!(bind! &m ")]
    _, mixed = engine.run(setup + "!(module:scoped (eqs:install &doc))").to_python()
    yield "proof between calls", request(mixed, 7, live), YES
    yield "previous helper", request(mixed, 0, block("", [], slot(0)), "rec.plus"), YES
    yield "integer as proof", request(mixed, 7, live, "rec.agree"), OUT
    yield "integer as pair", request(mixed, 7, live, "rec.carry"), OUT
    yield "unary helper", request(mixed, 7, live, "rec.copy"), OUT
    for title, i, replacement in [
        ("hidden definition of addition", 5, mixed[2]),
        ("hidden definition of multiplication", 6, mixed[15]),
        ("wrong arity", 5, mixed[6]),
        ("wrong proof owner", 18, mixed[19]),
        ("wrong proof scope", 8, (mixed[8][0], 1, mixed[8][2])),
    ]:
        changed = (*mixed[:i], replacement, *mixed[i+1:])
        yield title, request(changed, 7, live), OUT

    flipped = source(HELPERS)
    yield "other clause order", request(flipped, 7, live), YES
    yield "mixed clause order", request((rows[0], rows[1], rows[3], rows[2], *rows[4:]), 7, live), YES
    yield "missing row", request(rows[:-1], 7, live), OUT
    yield "swapped declarations", request((*rows[:-2], rows[-1], rows[-2]), 7, live), OUT
    yield "wrong scope", request((*rows[:2], (rows[2][0], 2, rows[2][2]), *rows[3:]), 7, live), OUT
    yield "forward call", request((rows[0], *rows[4:7], *rows[1:4], rows[8], rows[7]), 7, live), OUT
    yield "duplicate", request((rows[0], *rows[1:4], *rows[1:4], rows[7], rows[7]), 7, live), OUT
    changed = source(HELPERS.replace("(rec.plus zero $x) $x", "(rec.plus zero $x) zero"))
    yield "old body, new clauses", request((*changed[:-2], *flipped[-2:]), 7, live), OUT
    yield "new body, old clauses", request((*flipped[:-2], *changed[-2:]), 7, live), OUT
    yield "helper no longer adds", request(changed, 7, live), MISS
    power = source(HELPERS + """
        (Record (: rec.pow (Pi i Nat (Pi a Nat Nat))))
        (Record (= (rec.pow zero $x) (succ zero)))
        (Record (= (rec.pow (succ $k) $b) (rec.times $b (rec.pow $k $b))))""")
    yield "nonlinear", request(power, 7, live, "rec.pow"), MISS
    yield "still available", request(power, 7, live), YES

    # Specializing on opposite sides must not exchange a verdict.
    asym = source("""
        (Record (: rec.shift (Pi n Nat (Pi m Nat Nat))))
        (Record (= (rec.shift zero) (fn x Nat x)))
        (Record (= (rec.shift (succ $k)) (fn y Nat (succ (succ (App (rec.shift $k) y))))))""")
    depth = (S("Depth"), 7)
    a = block("+", [put(0, "+", 14, slot(0))], slot(0))
    b = block("+*", [put(1, "*", slot(0), 2), put(0, "+", 7, slot(1))], slot(0))
    for code, expected, swapped in [(a, YES, NO), (b, NO, YES)]:
        yield "fixed depth", request(asym, depth, code, "rec.shift"), expected
        yield "fixed parameter", request(asym, 7, code, "rec.shift"), swapped
    yield "ambiguous axis", request(asym, (S("Depth"), 7, 7), a, "rec.shift"), OUT

    # Each helper and caller chooses its own calling convention. The
    # last input has the same scope either way, not the same syntax.
    for plus in (False, True):
        for times in (False, True):
            add = ("(Record (= (rec.plus zero) (fn x Nat x))) "
                   "(Record (= (rec.plus (succ $k)) (fn x Nat (succ (App (rec.plus $k) x)))))"
                   if plus else
                   "(Record (= (rec.plus zero $x) $x)) "
                   "(Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))")
            x = "y" if times else "$b"
            prod = f"(App (rec.times $k) {x})" if times else f"(rec.times $k {x})"
            body = f"(App (rec.plus {x}) {prod})" if plus else f"(rec.plus {x} {prod})"
            multiply = ("(Record (= (rec.times zero) (fn y zero))) "
                        f"(Record (= (rec.times (succ $k)) (fn y {body})))" if times else
                        "(Record (= (rec.times zero $x) zero)) "
                        f"(Record (= (rec.times (succ $k) $b) {body}))")
            header = "(Record (: rec.{} (Pi n Nat (Pi m Nat Nat))))"
            joint = source(f"{header.format('plus')} {add} {header.format('times')} {multiply}")
            yield "call forms", request(joint, 7, live), YES
            yield "changed parameter", request(joint, 8, live), NO
            if times and plus:
                yield "curried live, wrong methods", request((*joint[:-2], *flipped[-2:]), 7, live), OUT
                # Strip Ref from a still-unevaluated call. Its argument
                # slots and the supplied induction methods are unchanged.
                def ordinary(term):
                    if not isinstance(term, tuple):
                        return term
                    fields = term[1:] if term[:1] == (S("Ref"),) else term
                    return tuple(map(ordinary, fields))

                stripped = (*joint[:6], ordinary(joint[6]), *joint[7:])
                if stripped == joint:
                    raise AssertionError("no held call changed")
                yield "unlinked callback", request(stripped, 7, live), OUT


def review(host, engine, claims, grouped):
    batch = [article for _, article, _ in claims]
    lines = [host._line(a) for a in batch]
    wire = host._input(batch, lines)
    if len(wire.splitlines()) != (1 if grouped else len(batch)):
        raise AssertionError("incorrect factoring of the source")
    result, = host.verify(engine, batch).to_python()
    if result[:2] != (S("Audited"), host.authority):
        raise AssertionError(str(result)[:140])
    for (name, _, verdict), line, receipt in zip(claims, lines, result[2], strict=True):
        expected = (S("Receipt"), hashlib.sha256(line.encode("ascii")).hexdigest(), S(verdict))
        if receipt != expected:
            raise AssertionError((name, receipt, expected))
    return result[2], len(wire)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_linked_plan.lean"]
    with Engine(language="relay") as e:
        host = LinkedPlan(e, command, "reader", cwd=args.lean_project, timeout=180)
        e.run(EXAMPLE.read_text().split("!(ask)")[0])
        rows, = e.eval("(module:scoped &m)").to_python()
        live, = e.eval("(method:plan &p)").to_python()
        observed = e.run("""!(bind! &cancel (method:prepare (fn n (+ n (* 0 (* n n))))))
            !(method:plan &cancel)
            !(App &cancel 4000000000)
            !(method:stats &cancel)""").to_python()
        if observed[2:] != [4000000000, (S("Executions"), 0, 1, 0, S("declined"))]:
            raise AssertionError(observed)
        batch = list(cases(rows, live, observed[1]))
        extra = list(revisions(e, rows, live))
        same, shared_size = review(host, e, batch, True)
        all_receipts, _ = review(host, e, batch + extra, False)
        if all_receipts[:len(batch)] != same:
            raise AssertionError("grouping changed a receipt")
        separate_size = sum(len(host._line(a))+1 for _, a, _ in batch)
        print(f"PASS: {len(batch)} linked plans, {len(extra)} controls, "
              f"{dict(Counter(v for _, _, v in batch + extra))}; "
              f"{separate_size} to {shared_size} transmitted bytes")
        if e.eval("(ask)").to_python() != [(S("Answer"), 294)]:
            raise AssertionError("different layout, same arithmetic")
        edit = e.run("""!(add-atom &local (quote (: * (-> Number Number Number))))
                        !(ask)
                        !(aff:apply &candidate 42)""").to_python()
        if edit != [(), (S("NotReviewed"), S("Changed")), S("Changed")]:
            raise AssertionError(edit)
        calls = host.invocations
        host.withdraw()
        if (e.eval("(ask)").to_python() != [(S("NotReviewed"), S("Unavailable"))]
                or host.invocations != calls):
            raise AssertionError("withdrawn reviewer")
        print("PASS: live execution, changed working Space and service withdrawal")


if __name__ == "__main__":
    main()
