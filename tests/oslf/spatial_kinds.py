"""One logic observes bag partitions, set covers and vector cuts."""
import argparse
from itertools import product
import json
from pathlib import Path
import tempfile

from spatial import batch
from structural import run
from vocabulary import check as check_vocabulary


def value(kind, entries):
    return "(" + " ".join((kind, *entries)) + ")"


def canonical(kind, entries):
    if kind == "set":
        return tuple(sorted(set(entries)))
    if kind == "bag":
        return tuple(sorted(entries))
    return tuple(entries)


def splits(kind, entries):
    xs = canonical(kind, entries)
    if kind == "vec":
        return {(xs[:i], xs[i:]) for i in range(len(xs) + 1)}
    # 1 sends to the first component, 2 to the second, 3 to both.
    choices = (1, 2, 3) if kind == "set" else (1, 2)
    return {(tuple(x for d, x in zip(ds, xs) if d & 1), tuple(x for d, x in zip(ds, xs) if d & 2))
            for ds in product(choices, repeat=len(xs))}


def matrix(command, source, homogeneous):
    checks = []
    for kind in ("bag", "set", "vec"):
        probes = [(), ("A",), ("B",), ("A", "B"), ("B", "A"), ("A", "A")]
        for n in range(4):
            for xs in product("AB", repeat=n):
                subject, parts = value(kind, xs), splits(kind, xs)
                checks.append((f"(empty {kind})", subject, not xs))
                checks.append((f"(single {kind} top)", subject, homogeneous or len(canonical(kind, xs)) == 1))
                checks.append((f"(everySingle {kind} bot)", subject,
                               not homogeneous and len(canonical(kind, xs)) != 1))
                for left, right in product(probes, repeat=2):
                    a, b = value(kind, left), value(kind, right)
                    exists = (canonical(kind, left), canonical(kind, right)) in parts
                    checks.extend([(f"(split {kind} (is {a}) (is {b}))", subject, exists),
                                   (f"(everySplit {kind} (isNot {a}) (isNot {b}))", subject, not exists)])
    batch(command, source, checks, "threads=3")
    return len(checks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    flat = Path("tests/tcalc/supplied_sets.module")
    raw = Path("tests/oslf/Collections.module")
    count = matrix(command, flat, True) + matrix(command, raw, False)
    print(f"{count} spatial observations agree with independent partitions, covers and cuts")
    batch(command, raw, [
        ("(split set (is (set A)) (is (set A)))", "(set A A)", True),
        ("(split bag (is (bag A)) (is (bag A)))", "(bag A)", False),
        ("(split vec (is (vec B)) (is (vec A)))", "(vec A B)", False),
        ("(built Seen (single set (is A)))", "(Seen (set A A))", True),
        ("(built Seen (typed (set Item)))", "(Seen (set A A))", True),
        ("(built Pending (typed (set Item)))", "(Pending (bag A A))", False),
        ("(built Ordered (typed (vec Item)))", "(Ordered (vec B A))", True),
        ("(built Ordered (split vec (single vec (is A)) top))", "(Ordered (vec B A))", False),
        ("(built Pending (split bag (single bag (is A)) top))", "(Pending (bag B A))", True),
        ("(dia (is (Saved (set B))))", "(Seen (set A A))", True),
        ("(dia (is (Saved (set A B))))", "(Seen (set A A))", True),
        ("(atLeast 2 top)", "(Seen (set A A))", True),
        ("(atLeast 2 top)", "(bag A A)", False),
        ("(dia (is (vec B B)))", "(vec A B)", True),
        ("(dia top)", "(vec B A)", False),
        ('("before:Register" top:Registry)', "(set B B)", True),
        ('("before:Save" top:Snapshot)', "(Saved (set))", False),
        ("(dia (is (bag B B)))", "(bag B A)", True),
        ("(is (vec A B))", "(vec B A)", False),
        ("(is (set A B))", "(set B A B)", True),
        ("(is (bag A B))", "(bag B A B)", False),
        ("(single set top)", "(bag A)", False),
    ])
    batch(command, flat, [
        ("(is A)", "(set A A US)", True),
        ("(is A)", "(bag A A UB)", False),
        ("(is A)", "(vec A UV UV)", True),
        ("(is A)", "(bag A US)", False),
        ("(split bag (empty set) top)", "(bag US A)", True),
        ("(split vec top (empty bag))", "(vec A UB)", True),
        ("(everySplit set (nonEmpty vec) bot)", "(set UV A)", False),
        ("(dia (is Done))", "(Select (set A B) (set B A))", True),
        ("(atLeast 2 top)", "(Remainder (set A B) A)", True),
        ("(dia (is B))", "(Remainder (set A B) A)", True),
        ("(dia (is (set A B)))", "(Remainder (set A B) A)", True),
        ("(dia (is Done))", "(Divide (bag A B) B)", True),
        ("(dia (is Done))", "(Prefix (vec A B) B)", False),
        ("(dia (is Done))", "(Prefix (vec A B) A)", True),
    ])
    many = ["A"]
    for _ in range(72):
        many.append(f"(Tag {many[-1]})")
    large = value("set", many)
    last = value("vec", many[-3:])
    batch(command, flat, [
        (f"(split set (is {many[-1]}) top)", large, True),
        ("(split set (is B) top)", large, False),
        (f"(split set (is {large}) (is {large}))", large, True),
        (f"(split vec top (is {last}))", value("vec", many), True),
        (f"(split vec (is {last}) top)", value("vec", many), False),
    ], "work=400")
    # Explicit members of a nonflattening result cannot all disappear.
    # An empty remainder still permits precisely the singleton target.
    for rule, sort, kind in (("Rotate", "Stream", "vec"), ("Collect", "Stock", "bag"),
                             ("Register", "Registry", "set")):
        some = f'("before:{rule}" top:{sort})'
        all_false = f'("alwaysBefore:{rule}" bot:{sort})'
        batch(command, raw, [
            (some, value(kind, ()), False), (all_false, value(kind, ()), True),
            (some, value(kind, ("B",)), True), (all_false, value(kind, ("B",)), False),
        ])
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        generated = Path(directory) / "Predicates.module"
        for src in [flat, raw]:
            image = json.loads(run(command, "--ntt", src))
            laws = {c["collection"]: c for c in image["spatial"]}
            assert laws["vec"]["ordered"] and laws["bag"]["multiplicity"] and not laws["set"]["multiplicity"]
            check_vocabulary(command, src, generated)
        repeated = Path(directory) / "Repeated.module"
        repeated.write_text(raw.read_text().replace('"B", ...rest', '"B", "B", ...rest'))
        batch(command, repeated, [
            ('("before:Rotate" top:Stream)', "(vec B)", False),
            ('("before:Collect" top:Stock)', "(bag B)", False),
            ('("before:Register" top:Registry)', "(set B)", True),
        ])
        ambiguous = Path(directory) / "Ambiguous.module"
        ambiguous.write_text(raw.read_text().replace("Terms {", 'Terms { "Alt" . p:Vec(Item) |- : Stream;'))
        assert "ambiguous bare" in run(command, "--ntt", ambiguous, ok=False)
    print("Wrapped and bare collections, shared elements, distinct units and conditional remainders passed")


if __name__ == "__main__":
    main()
