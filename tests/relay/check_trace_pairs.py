"""Distinguish two synchronous output languages by enumerating their words."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random

from check_ambient import term
from check_views import observation, parse
from conformance import Relay


IMPORT = "!(import! &self relay_trace_pairs)\n"
ROOT = Path(__file__).resolve().parents[2]


def languages(machine, reports):
    """Emit complete prefix languages one tick at a time for just ONE machine."""
    _, i, rows, labels = machine
    paths = {(i, ())}
    while True:
        emitted = {(state, word + (reports[labels[state]],)) for state, word in paths}
        yield {word for _, word in emitted}
        paths = {(j, word) for state, word in emitted for j in rows[state]}


def reference(letters, left, right, d):
    reports = [observation((i, letters), d) for i in range(len(letters))]
    return compare_words(left, right, reports)


def compare_words(left, right, reports):
    logs = zip(languages(left, reports), languages(right, reports))
    # A common word longer than the number of state pairs repeats one
    # pair along its witnessing runs, so it admits infinite continuation.
    for n in range(1, len(left[2]) * len(right[2]) + 2):
        a, b = next(logs)
        if a.isdisjoint(b):
            return n
    return None


def cases():
    # Exhaust rooted two-state total systems over a two-letter alphabet.
    # Permuting the two states lets us fix each starting index to zero.
    letters = ((), (1,))
    systems = [("Monitor", 0, rows, labels)
               for rows in product(((0,), (1,), (0, 1)), repeat=2)
               for labels in product(range(2), repeat=2)]
    for left, right in product(systems, repeat=2):
        yield letters, left, right, 1
    # Nonzero starts, parallel edges, memory cycles and equal messages
    # supplied by different nodes. Keep enumeration small.
    rng = random.Random(3317)
    for _ in range(64):
        letters = ((), (2,), (1,), (0, 1), (0, 0), (0, 1, 0))

        def machine():
            rows = tuple(rng.choices(range(3), k=rng.randint(1, 2)) for _ in range(3))
            return "Monitor", rng.randrange(3), rows, rng.choices(range(6), k=3)

        yield letters, machine(), machine(), rng.randrange(4)


def validate_path(path, case):
    letters, left, right, d = case
    assert path[0] == (left[1], right[1]) and path[-1] in path[:-1]
    for i, j in path:
        assert observation((left[3][i], letters), d) == observation((right[3][j], letters), d)
    for (i, j), (x, y) in zip(path, path[1:]):
        assert x in left[2][i] and y in right[2][j]


def compare(r):
    totals = Counter()
    samples = list(cases())
    for start in range(0, len(samples), 32):
        batch = samples[start:start + 32]
        exprs = []
        for sample in batch:
            args = " ".join(map(term, sample))
            exprs.append(f"!(let $p (twin:diagnose {args}) (Test $p (twin:check {args} $p)))")
        run = r.execute(IMPORT + "\n".join(exprs), "--quiet")
        if run.returncode or run.stderr:
            raise AssertionError((start, run.returncode, run.stderr))
        for sample, line in zip(batch, run.stdout.splitlines(), strict=True):
            assert line.startswith("[") and line.endswith("]"), line
            tag, proof, checked = parse(line[1:-1])
            assert (tag, checked) == ("Test", "True"), (sample, line)
            n = reference(*sample)
            totals[n] += 1
            if n is None:
                assert proof[0] == "Ambiguous", (sample, line)
                validate_path(proof[1], sample)
            else:
                assert proof[:2] == ("Separated", n), (sample, line, n)
    assert totals[None] and totals[1] and totals[2] and totals[3]
    return totals


def demo(r):
    path = ROOT / "examples/relay/retry_observers.metta"
    r.check(path.read_text(),
            "(AtDepth 1 (Ambiguous ((0 0) (1 1) (1 1))))", "True",
            "(AtDepth 2 (Separated 4 (((0 0) 3) ((2 2) 2) ((1 2) 2) ((3 3) 1) ((1 3) 1))))",
            "True", "False", "(Reading True False (Material foundation 0 ((1 2) (3) (4) () ())))",
            "(Separated 2 (((0 0) 1)))",
            "((LogPlan (Depth 2) (Records 4) True) (LogPlan (Depth 3) (Records 2) True))",
            "False", "(Ambiguous ((0 0) (1 2) (1 2)))",
            "(Separated 2 (((0 0) 1)))", "(Local Checked Rejected)", "(Finer Rejected)",
            args=("--quiet",))


def controls(r):
    # A two-element fibre. Removing one branch or giving an upper bound
    # without the longest branch is not an exact result.
    setup = IMPORT + """!(bind! &l (() (1)))
!(bind! &a (Monitor 0 ((1 2) (3) (3) (3)) (0 0 0 1)))
!(bind! &b (Monitor 0 ((0)) (0)))
"""
    rank = "(Separated 3 (((1 0) 1) ((0 0) 2) ((2 0) 1)))"
    r.check(setup + f"""
!(twin:check &l &a &b 1 {rank})
!(twin:check &l &a &b 1 (Separated 3 (((1 0) 1) ((0 0) 2))))
!(twin:check &l &a &b 1 (Separated 3 (((1 0) 1) ((0 0) 2) ((1 0) 1))))
!(twin:check &l &a &b 1 (Separated 4 (((1 0) 2) ((0 0) 3) ((2 0) 1))))
!(twin:check &l &a &b 0 {rank})
!(twin:check &l &a &b 1 (Ambiguous ((0 0) (1 0) (1 0))))
!(twin:check &l &a &b 0 (Ambiguous ((3 0) (3 0))))
!(twin:check &l &a &b 0 (Ambiguous ((0 0) (2 0) (3 0))))
!(twin:check &l &a &b 0 (Ambiguous ((0 0) (2 0) (3 0) (3 0))))
!(let (Compatible $ps $g) (twin:product &l &a &b 0) (set:interpret $g foundation))
!(let (Compatible $ps $g) (twin:product &l &a &b 1) (set:interpret $g foundation))
""", "True", *["False"] * 7, "True", "(Outside foundation cyclic)",
            "(Material foundation 0 ((1 2) () ()))", args=("--quiet",))
    r.check(setup + """
!(twin:diagnose &l &a (Monitor 0 (()) (0)) 1)
!(twin:diagnose &l &a (Monitor 0 ((0)) ()) 1)
!(twin:diagnose &l &a (Monitor 0 ((0)) (2)) 1)
!(twin:diagnose &l &a (Monitor 0 ((2)) (0)) 1)
!(twin:diagnose &l &a &b -1)
!(twin:diagnose ((2)) &a &b 1)
!(twin:diagnose &l &a (quote $m) 1)
!(twin:check &l &a &b 1 (quote (Separated 3 $r)))
!(twin:check &l &a &b 0 (Ambiguous ((0 0) (9 0) (9 0))))
!(twin:check &l &a &b 1 (Separated 3 (((0 0) -1))))
!(twin:check &l &a &b 1 (Separated 3 (wrong)))
!(twin:check &l &a &b 1 (Ambiguous ()))
""", *["(Invalid monitor)"] * 4, "(Invalid observer)", "(Invalid observer)",
            "(Unresolved open monitor)", *["False"] * 5, args=("--quiet",))


def fibres(r):
    # The alphabet contains parallel edges and two different names for
    # a loop. Derive the numeric dictionary independently by extensional
    # equality. No oracle reads the checker or its proposed type.
    letters = ((), (0, 0), (1,), (2,), (4,), (4,))
    a = ("Monitor", 0, ((0,), (0,), (1,)), (4, 3, 0))
    b = ("Monitor", 1, ((0,), (1,), (2,), (3,)), (0, 1, 2, 5))
    for d in range(4):
        views = [observation((i, letters), d) for i in range(len(letters))]
        dictionary = list(dict.fromkeys(views))
        codes = [dictionary.index(x) for x in views]
        rows = list(product(range(len(a[2]) + 1), range(len(b[2]) + 1),
                            range(len(dictionary) + 1)))
        answers = ["Checked" if i < len(a[2]) and j < len(b[2]) and
                   codes[a[3][i]] == k == codes[b[3][j]] else "Rejected" for i, j, k in rows]
        query = f"""!(import! &self relay_trace_fibres)
!(let (Fibre $dict $type) (twin:fibre {term(letters)} {term(a)} {term(b)} {d})
   (map-atom {term(rows)} ($i $j $k)
     (let $p (twin:point $i $j $k) (car-atom (type:check $p $type)))))
"""
        r.check(query, term(answers), args=("--quiet",))


def options(r):
    # For L letters at most L-1 strict splits are possible. Use nested
    # sets instead of colour numbers or a data-dependent stopping test.
    # Include a distinction that first appears after a four-edge prefix.
    generated = list(cases())
    samples = generated[:-64:19] + generated[-64:]
    samples.append((((), (0,), (1,), (2,), (3,), (5,)),
                    ("Monitor", 0, ((0,),), (4,)), ("Monitor", 0, ((0,),), (5,)), 0))
    for letters, left, right, _ in samples:
        best = []
        reports = [None] * len(letters)
        for d in range(len(letters)):
            delay = compare_words(left, right, reports)
            if delay is not None and (not best or delay < best[-1][1]):
                best.append((d, delay))
            reports = [frozenset(reports[i] for i in row) for row in letters]
        args = " ".join(map(term, (letters, left, right)))
        query = f"""!(case (twin:options {args})
   (((Options $opts)
     (Options (map-atom $opts ($d (Separated $n $table))
       ($d $n (twin:check {args} $d (Separated $n $table))))))
    ((Stable $d (Ambiguous $ps))
     (Stable (twin:check {args} $d (Ambiguous $ps))))))
"""
        expected = term(("Options", [(d, n, "True") for d, n in best])) if best else "(Stable True)"
        r.check(IMPORT + query, expected, args=("--quiet",))
    return len(samples)


def shapes(r):
    # Once histories reconverge, a distinct word need not imply a
    # distinct pair of residual states. These are counts, not timings.
    letters = ((), (1,))
    query = """!(let (Compatible $ps (Picture $i $rs)) (twin:product {args})
   (Size (size-atom $ps) (foldl-atom $rs 0 $n $r (+ $n (size-atom $r)))))
"""
    for k in (4, 8, 16):
        # Print k independent binary choices, then opposing permanent flags.
        rows = [(1, 2)]
        for i in range(k):
            children = (3 + 2*i, 4 + 2*i) if i + 1 < k else (2*k + 1,)
            rows.extend([children, children])
        rows.append((2*k + 1,))
        a, b = [("Monitor", 0, rows, [0] + [0, 1]*k + [v]) for v in (1, 0)]
        words = [next(w for i, w in enumerate(languages(m, (0, 1))) if i == k) for m in (a, b)]
        assert len(words[0] & words[1]) == 2**k
        args = " ".join(map(term, (letters, a, b, 1)))
        r.check(IMPORT + query.format(args=args) + f"""
!(let (Separated $n $proof) (twin:diagnose {args})
   (Deadline $n (twin:check {args} (Separated $n $proof))))
""", f"(Size {1+2*k} {4*k-2})", f"(Deadline {k+2} True)", args=("--quiet",))

    # Conversely a single visible word can require a dense product.
    for k in (1, 2, 4):
        m = ("Monitor", 0, [tuple(range(k))]*k, [0]*k)
        args = " ".join(map(term, (letters, m, m, 1)))
        r.check(IMPORT + query.format(args=args), f"(Size {k*k} {k**4})", args=("--quiet",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    r = Relay(parser.parse_args().binary)
    demo(r)
    controls(r)
    fibres(r)
    shapes(r)
    sweeps = options(r)
    totals = compare(r)
    print(f"PASS: {sum(totals.values())} monitor comparisons "
          f"({totals[None]} with a common infinite trace); {sweeps} depth sweeps; "
          f"{r.count - sweeps} example and control observations")


if __name__ == "__main__":
    main()
