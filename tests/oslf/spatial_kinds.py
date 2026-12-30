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


def independent_laws(command):
    # A homogeneous operation can name its empty member and erase
    # singletons independently. Re-run the same questions in all four
    # presentations, including an empty literal nested in a singleton.
    for theory, flat, unit in (("Plain", False, False), ("Flat", True, False),
                               ("Unital", False, True), ("Soup", True, True)):
        source = f"tests/tcalc/kept_laws.module#{theory}"
        [law] = json.loads(run(command, "--ntt", source))["spatial"]
        assert law["flatten"] == flat and (law.get("unit") == "U") == unit
        batch(command, source, [
            ("(is U)", "(bag)", unit),
            ("(is A)", "(bag A)", flat),
            ("(is (bag A B))", "(bag (bag A) B)", flat),
            ("(is (bag A))", "(bag A U)", unit),
            ("(is (bag A))", "(bag A (bag))", flat or unit),
            ("(single bag (is A))", "A", flat),
            ("(single bag (is U))", "(bag)", unit),
            ("(single bag (is (bag)))", "(bag)", flat or unit),
            ("(split bag (empty bag) (is A))", "A", flat),
            ("(split bag (is A) (is A))", "(bag A)", False),
            ("(split bag (is A) (is A))", "(bag A A)", flat),
        ])


def replacements(command, folder):
    source = Path("tests/tcalc/argument_partitions.module")
    for theory, kind in [("VectorEntry", "vec"), ("BagEntry", "bag"), ("SetEntry", "set")]:
        sel = f"{source}#{theory}"
        [law] = json.loads(run(command, "--ntt", sel))["spatial"]
        assert law["collection"] == kind and law["unit"] == "Unit" and law["flatten"]
        batch(command, sel, [
            ("(is (Items A B))", "(Items B A)", kind != "vec"),
            ("(is (Items A B))", "(Items (Items A Unit) B)", True),
            ("(is A)", "(Items A A)", kind == "set"),
            (f"(split {kind} (is A) (is A))", "A", kind == "set"),
        ])
    [wrapped] = json.loads(run(command, "--ntt", f"{source}#Wrapped"))["spatial"]
    assert not wrapped["flatten"] and "unit" not in wrapped
    # A change in the law, even with its name intact, voids admission.
    raw = source.read_text()
    changed = folder / "Edited.module"
    for before, after, theory in [
            ('"Pair"(x,"Pair"(y,z))', '"Pair"(x,"Pair"(z,y))', "VectorEntry"),
            ('RightUnit . x:T |-', 'RightUnit . x:T | x ~> x |-', "VectorEntry"),
            ('"Pair"(y,x)', '"Pair"(x,y)', "BagEntry"),
            ('"Pair"(x,x) = x', '"Pair"(x,x) = "Unit"', "SetEntry")]:
        assert raw.count(before) == 1
        changed.write_text(raw.replace(before, after))
        assert "do not justify" in run(command, "--ntt", f"{changed}#{theory}", ok=False)
    print("Association, unit, exchange and contraction validated before collection replacement")


def scoped_formations(command):
    source = "tests/tcalc/modules/gslt/ScopedCollections.module#Both"
    # Joining a storage language introduces a second spelling at P.
    # Neither the original rule nor the raw bag acquires that spelling.
    raw = "(as BagOfP (bag A B))"
    batch(command, source, [
        ("(dia (rule Comm) top)", "(Par A B)", True),
        ("(dia (rule Comm) top)", "(Store A B)", False),
        ("(dia (rule Comm) top)", "(Save A B)", False),
        ("(dia (rule Comm) top)", raw, False),
        ("(dia (rule Comm:BagOfP) top)", raw, True),
        ("(dia (rule Comm:BagOfP) top)", "(Par A B)", False),
        ("(dia:Comm:BagOfP top:BagOfP)", raw, True),
        ("(dia:Unpack top:P)", raw, True),
    ])
    print("A join keeps the original bag, its structural field and later storage distinct")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    flat = Path("tests/tcalc/supplied_sets.module")
    raw = Path("tests/oslf/Collections.module")
    count = matrix(command, flat, True) + matrix(command, raw, False)
    independent_laws(command)
    scoped_formations(command)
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
        replacements(command, Path(directory))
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
