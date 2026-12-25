"""Replay actual material certificates and damaged controls with the independent checker."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import random
import subprocess

from cetta import Engine
from cetta.conversion import _wire
from check_ambient import compare, source


def corpus(engine):
    rng = random.Random(4655)
    def graph():
        n = rng.randrange(1, 6)
        return rng.randrange(n), [rng.choices(range(n), k=rng.randrange(4)) for _ in range(n)]

    for _ in range(80):
        a, b = graph(), graph()
        for op, truth in zip(["Equal", "Member"], compare(a, b)):
            request = [op, ["Picture", *a], ["Picture", *b]]
            x, y = [f"(set:interpret {source(g)} aczel)" for g in (a, b)]
            receipt, = engine.eval(f"(set:explain ({op} {x} {y}))").to_python()
            answer, witness = _wire(receipt)
            if answer != ("Yes" if truth else "No"):
                raise AssertionError((request, answer, truth))
            yield [*request, [answer, witness]], "Established"
            if truth:
                _, cs, hits = witness
                damage = ["Bisimulation", cs, hits + [len(b[1])+100]]
            else:
                _, depth, cs = witness
                damage = ["Separated", depth, cs[:-1]]
            yield [*request, [answer, damage]], "Rejected"
            yield [op, ["Picture", 1, [[]]], request[2], [answer, witness]], "Outside"
            yield [*request, ["Open", 0, []]], "Outside"

    # A forged positive relation, and a separating round that never
    # occurred. Both tables have the right length and natural entries.
    empty = ["Picture", 0, [[]]]
    loop = ["Picture", 0, [[0]]]
    yield ["Equal", empty, loop, ["Yes", ["Bisimulation", [0, 0], [0]]]], "Rejected"
    yield ["Equal", empty, empty, ["No", ["Separated", 1, [0, 1]]]], "Rejected"


def views(engine):
    rng = random.Random(9711)
    for _ in range(32):
        size = rng.randrange(1, 6)
        p = rng.randrange(size), [rng.choices(range(size), k=rng.randrange(4)) for _ in range(size)]
        for d in range(5):
            term, = engine.eval(f"(set:observe (set:interpret {source(p)} aczel) {d})").to_python()
            message = _wire(term)
            picture = ["Picture", *p]
            yield ["View", picture, d, message], "Established"
            yield ["View", picture, d+1, message], "Rejected"
            yield ["View", picture, d, ["Shadow", d, message[2] + [[[]]]]], "Rejected"
    # A legitimate report from another source can cross to the loop
    # at depth one, but the same transfer fails at depth two.
    loop = ["Picture", 0, [[0]]]
    for d, wanted in [(1, "Established"), (2, "Rejected")]:
        value, = engine.eval(f"(set:observe (Picture 0 ((1) ())) {d})").to_python()
        yield ["View", loop, d, _wire(value)], wanted
    yield ["View", loop, 1, ["Shadow", 1, [[[0, 0]]]]], "Rejected"
    yield ["View", loop, 1, ["Shadow", 1, [[[-1]]]]], "Outside"


def class_queries(engine):
    rng = random.Random(351)
    for i in range(32):
        def graph():
            n = rng.randrange(1, 5)
            return rng.randrange(n), [rng.choices(range(n), k=rng.randrange(4)) for _ in range(n)]

        x, y, z = [f"(set:interpret {source(graph())} compact)" for _ in range(3)]
        f = [f"(Both (Inside {y}) (Contains {z}))",
             f"(Either (Is {y}) Self)",
             f"(Both All (Either (Contains {z}) (Inside {y})))",
             f"(Both (Is {y}) (Is {z}))"][i % 4]
        query = f"(set:comprehend {f})"
        a, = engine.eval(x).to_python()
        b, = engine.eval(query).to_python()
        src, cls = _wire(a), _wire(b)
        yes, = engine.eval(f"(set:ask (Member {x} {query}))").to_python()
        if not isinstance(yes, bool):
            raise AssertionError((src, cls, yes))
        yield ["Member", src, cls, yes], "Established"
        yield ["Member", src, cls, not yes], "Rejected"
        for d in range(4):
            answer, = engine.eval(f"(set:screen-class (set:observe {x} {d}) {query})").to_python()
            observed = _wire(answer)
            wrong = ["Open" if observed[0] == "Excluded" else "Excluded", d]
            yield ["Screen", src, cls, d, observed], "Established"
            yield ["Screen", src, cls, d, wrong], "Rejected"
        yield ["Member", src, ["CompactClass", ["Not", "Self"]], False], "Outside"
        yield ["Member", ["Material", "aczel", *src[2:]], cls, yes], "Outside"


def symbolic_classes(engine):
    # The parameters include an empty graph, a finite chain, a loop,
    # and a shared graph with a redundant port.
    ps = [f"(set:interpret {source(g)} compact)" for g in
          [(0, [[]]), (0, [[1], []]), (0, [[0]]), (0, [[0, 1, 1], []])]]
    tests = ["All", "Self"]
    tests += [f"({head} {p})" for p in ps for head in ("Is", "Inside", "Contains")]
    tests += [f"(Both Self (Is {ps[0]}))", f"(Either (Is {ps[1]}) (Is {ps[2]}))",
              f"(Both (Inside {ps[3]}) (Contains {ps[0]}))", f"(Both Self (Contains {ps[0]}))"]
    rng = random.Random(218)
    def generate(depth):
        if not depth or rng.randrange(4) == 0:
            return rng.choice(tests)
        op = rng.choice(("Both", "Either"))
        return f"({op} {generate(depth-1)} {generate(depth-1)})"

    def ask(x, y):
        program = f"""(let* (($x (set:comprehend {x})) ($y (set:comprehend {y})))
                           (Reply $x $y (set:ask (Member $x $y))
                            (set:ask (Subset $x $y)) (set:ask (Equal $x $y))
                            (set:separate $x $y)))"""
        (_, a, b, verdict, included, equal, reason), = engine.eval(program).to_python()
        for op, seen in [("InClass", verdict), ("Included", included), ("EqualClasses", equal)]:
            if not isinstance(seen, bool):
                raise AssertionError((x, y, op, seen))
            for value, expected in [(seen, "Established"), (not seen, "Rejected")]:
                yield [op, _wire(a), _wire(b), value], expected
        if included:
            if _wire(reason) != "Included":
                raise AssertionError((x, y, reason))
        else:
            tag, witness = _wire(reason)
            if tag != "Counterexample":
                raise AssertionError((x, y, reason))
            yield ["Separates", _wire(a), _wire(b), witness], "Established"
            yield ["Separates", _wire(b), _wire(a), witness], "Rejected"

    for a in tests:
        for b in tests:
            yield from ask(a, b)
    for _ in range(90):
        a = generate(3)
        yield from ask(a, "Self")
        yield from ask(a, generate(3))


def relation_pictures(engine):
    from check_ambient import term

    engine.import_("relation")
    rng = random.Random(6754)
    for count in range(24):
        pairs = [[rng.randrange(6), rng.randrange(6)] for _ in range(count)]
        if count > 2:
            pairs[-1] = pairs[0]
        m = 1 + max((z for row in pairs for z in row), default=-1)
        cost = m * (m + 1) // 2 + 9 * count + 1
        question = f"(relation:build (quote {term(pairs)})"
        result, = engine.eval(f"{question} {cost})").to_python()
        early, = engine.eval(f"{question} {cost - 1})").to_python()
        packed = _wire(result)
        if _wire(early) != ["Pending", "relation", cost] or packed[0] != "Picture":
            raise AssertionError((pairs, early, packed))
        _, root, rows = packed
        if len(rows) + sum(map(len, rows)) != cost or len(rows[root]) != count:
            raise AssertionError((pairs, packed, cost))
        yield ["Relation", m, pairs, packed], "Established"
        yield ["Relation", m+1, pairs, packed], "Rejected"
        if count:
            # Even a repeated pair must keep its own port address.
            damage = [row[:] for row in rows]
            damage[root] = damage[root][1:]
            yield ["Relation", m, pairs, ["Picture", root, damage]], "Rejected"
            if count > 2:
                damage = [row[:] for row in rows]
                damage[root][0], damage[root][-1] = damage[root][-1], damage[root][0]
                yield ["Relation", m, pairs, ["Picture", root, damage]], "Rejected"
    yield ["Relation", 1, [[-1, 0]], ["Picture", 0, [[]]]], "Outside"
    yield ["Relation", 10**80, [], ["Picture", 0, [[]]]], "Rejected"


def stream_pictures(engine):
    engine.eval("(import! &self stream (Unfold))")
    engine.eval("(import-as! &self stream-view stream)")
    # The source of the expected labels is arithmetic on the seed,
    # independent of the window cells or the computed projection.
    for seed in range(6):
        numeral = "(succ " * seed + "zero" + ")" * seed
        for advance in ("i", "(succ i)"):
            source = f"(quote (Unfold Nat Nat {numeral} (fn i (Pair i {advance}))))"
            for d in range(19):
                labels = [seed + (0 if advance == "i" else i) for i in range(max(0, d-1)//3)]
                clipped = [min(n, d - 3*(i+1)) for i, n in enumerate(labels)]
                m = max(clipped, default=-1) + 1
                view, = engine.eval(f"(stream:at-depth {source} {d})").to_python()
                packed = _wire(view)
                tag, root, rows = packed
                cost = m*(m+1)//2 + 10*len(labels) + 2
                if tag != "Picture" or len(rows) + sum(map(len, rows)) != cost:
                    raise AssertionError((seed, advance, d, packed))
                yield ["StreamWindow", d, m, labels, packed], "Established"
                yield ["StreamWindow", d, m, labels + [0], packed], "Rejected"
                yield ["StreamWindow", d, m, labels, ["Picture", root, [*rows[:-1], []]]], "Rejected"
                if labels:
                    wrong = [1 if labels[0] == 0 else 0, *labels[1:]]
                    yield ["StreamWindow", d, m, wrong, packed], "Rejected"
                    yield ["StreamWindow", d, m, labels[:-1], packed], "Rejected"
                    yield ["StreamWindow", d, m, labels, ["Picture", 0, rows]], "Rejected"
    yield ["StreamWindow", -1, 0, [], ["Picture", 0, [[0]]]], "Outside"
    yield ["StreamWindow", 10**80, 0, [], ["Picture", 0, [[0]]]], "Rejected"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-option", action="append", default=[])
    args = parser.parse_args()
    with Engine(language="relay") as engine:
        engine.import_("set")
        cases = [*corpus(engine), *views(engine), *class_queries(engine), *symbolic_classes(engine),
                 *relation_pictures(engine), *stream_pictures(engine)]
    data = "".join(json.dumps(q) + "\n" for q, _ in cases)
    run = subprocess.run(["lake", "env", "lean", *args.lean_option, "-DwarningAsError=true", "--run",
                          "scripts/relay_material.lean"], cwd=args.lean_project, input=data,
                         capture_output=True, text=True, check=True, timeout=120)
    results = run.stdout.splitlines()
    for (q, want), got in zip(cases, results, strict=True):
        if got != want:
            raise AssertionError((q, got, want))
    print("PASS: material evidence", dict(Counter(results)))


if __name__ == "__main__":
    main()
