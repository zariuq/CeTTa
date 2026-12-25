"""Compare factored answers and compact-set experiments with explicit proofs."""
import argparse
from itertools import product
from pathlib import Path
import random

from check_ambient import term
from check_theories import ROOT, run, check
from check_views import parse


IMPORT = "!(import-as! &self evidence ev)\n!(import! &self stock)\n"
IDS = ("a", "b", "c", "d")
CUTS = [frozenset(x for x, bit in zip(IDS, flags) if bit) for flags in product([0, 1], repeat=4)]


def enumerate_paths(tree):
    # List entries are occurrences; each entry is a set of requirements.
    op, a, *tail = tree
    if op == "Given":
        return [{a}]
    b, = tail
    if op == "Via":
        return [s | {a} for s in enumerate_paths(b)]
    left, right = enumerate_paths(a), enumerate_paths(b)
    if op == "Either":
        return left + right
    assert op == "Both"
    return [s | t for s, t in product(left, right)]


def counts(tree):
    paths = enumerate_paths(tree)
    return {cut: sum(not (cut & s) for s in paths) for cut in CUTS}


def generate():
    rng = random.Random(1903)

    def proof(depth):
        if not depth or rng.randrange(4) == 0:
            return ("Given", rng.choice(IDS))
        op = rng.choice(("Either", "Via", "Both"))
        first = rng.choice(IDS) if op == "Via" else proof(depth - 1)
        return op, first, proof(depth - 1)

    for _ in range(12):
        p = proof(2)
        yield p, proof(3)
        yield p, ("Either", p, p)
        yield p, ("Via", rng.choice(IDS), p)


def observations(binary, p, a):
    rows = [IMPORT]
    expected = []
    weights, total = [], 0
    for i, cut in enumerate(CUTS):
        xs = tuple(x for x in IDS if x not in cut)
        live = term(xs)
        weights.append(("Weight", i + 1, xs))
        if a[cut]:
            total += i + 1
        rows.append(f"""!(let* (($p (quote {term(p)})) ($xs (quote {live})))
          (Reply (ev:holds $p $xs) (ev:count $p $xs)
                 (count (reify (ev:survives $p $xs)))))""")
        expected.append(f"(Reply {bool(a[cut])} {a[cut]} {a[cut]})")
        if i in (0, 5, 11, 15):
            rows.append(f"!(stock:observe (quote {term(p)}) (quote {live}) 60000)")
            expected.append(str(bool(a[cut])))
    rows.append(f"!(ev:mass (quote {term(p)}) (quote {term(weights)}))")
    return check(binary, "\n".join(rows), *expected, str(total))


def inclusion(binary, p, q, a, b):
    differences = {cut for cut in CUTS if a[cut] and not b[cut]}
    reply, = run(binary, IMPORT + f"!(stock:replace (quote {term(p)}) (quote {term(q)}) 60000)")
    if not differences:
        assert reply == "[Included]", (p, q, reply)
        return 0
    assert reply.startswith("[(Withdraw ") and reply.endswith(")]"), (p, q, reply)
    _, names = parse(reply[1:-1])
    selected = frozenset(names)
    assert len(names) == len(selected) and selected in differences, (p, q, reply)
    assert not any(cut < selected for cut in differences), (p, q, selected, differences)
    return 1


def controls(binary):
    n = check(binary, (ROOT / "examples/relay/stock_experiments.metta").read_text(),
              "(Counts 2 2)", "(Counts 1 0)", "True", "False",
              "(Experiment (Withdraw (D C)) (Counts 1 0))",
              "(Experiment (Withdraw (D B)) (Counts 1 0))",
              "(Withdraw (calibration))", "Included", "(Counts 2 0)",
              "Included", "Included", "(Counts 2 4)", "(Pending budget)", "Unknown")
    return n + check(binary, IMPORT + """
(= (groups $k)
   (if (== $k 0) (Given A) (Both (Either (Given A) (Given B)) (groups (- $k 1)))))
!(ev:count (groups 128) (A B))
!(ev:count (groups 128) (A A))
!(ev:holds (groups 128) (B))
!(ev:count (quote (Given $x)) (A))
!(ev:holds (Given A) (quote ($x)))
!(ev:holds (Either (Given A) (Unfinished B)) (A))
!(ev:count (Given A) 3)
!(ev:mass (Given A) (quote ((Weight 1 (A)) (Broken))))
!(ev:mass (Given A) (quote ((Weight -1 (A)))))
!(stock:replay (Given a) (Given b) (Withdraw (c)))
""", str(2**128), "1", "False", *["Unknown"]*6, "(Outside directory)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    tested = controls(binary)
    found = total = 0
    seen = set()
    for p, q in generate():
        a, b = counts(p), counts(q)
        for t, table in [(p, a), (q, b)]:
            if t not in seen:
                tested += observations(binary, t, table)
                seen.add(t)
        found += inclusion(binary, p, q, a, b)
        total += 1
    print(f"PASS: {tested} stock observations; {total - found} inclusions and {found} minimal withdrawals")


if __name__ == "__main__":
    main()
