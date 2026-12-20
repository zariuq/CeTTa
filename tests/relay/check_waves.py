"""An occurrence-allocation reference for simultaneous read/take experiments."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parents[2]


def subsets(xs):
    return [s for k in range(len(xs) + 1) for s in combinations(xs, k)]


def fire(row, bag, watch):
    # Choose the indices consumed. Reads can share any remaining copy,
    # even with the outside observer. Outputs are still unavailable.
    label, take, read, make = row
    for used in combinations(range(len(bag)), len(take)):
        if sorted(bag[i] for i in used) != sorted(take):
            continue
        rest = tuple(x for i, x in enumerate(bag) if i not in used)
        if all(x in rest for x in read + watch):
            yield label, tuple(sorted(rest + make))


@lru_cache(maxsize=None)
def table(row):
    # Two takes per key at most; every panel has all bags up to
    # three of each kind. Truth is computed by running the experiment.
    return frozenset((bag, watch, label, left)
                     for a, b in product(range(4), repeat=2)
                     for bag in [("A",) * a + ("B",) * b]
                     for watch in subsets(("A", "B"))
                     for label, left in fire(row, bag, watch))


def verdict(xs, ys):
    actual = frozenset().union(*(table(x) for x in xs))
    predicted = frozenset().union(*(table(y) for y in ys))
    return "Covers" if actual <= predicted else "Separates"


def cases():
    simple = [("m", ("A",) * t, ("A",) * r, ("A",) * m)
              for t, r, m in product(range(3), range(2), range(3))]
    for x, y in product(simple, repeat=2):
        yield [x], [y]
    rng = random.Random(463)

    def sample():
        def items():
            return ("A",) * rng.randrange(3) + ("B",) * rng.randrange(3)
        return rng.choice(["m", "n"]), items(), items(), items()

    for i in range(90):
        xs = [sample() for _ in range(1 + i % 3)]
        ys = [sample() for _ in range(i % 4)]
        if i % 2:
            ys.extend(reversed(xs))
            xs.append(xs[0])
        yield xs, ys


def encode(rows):
    def bag(keys):
        return "(" + " ".join(f"({k})" for k in keys) + ")"
    return "(quote (" + " ".join(f"(Action {n} {bag(t)} {bag(r)} {bag(p)})"
                                   for n, t, r, p in rows) + "))"


def experiments(r):
    panel = list(cases())
    setup = """!(import! &self relay_waves)
(= (verdict $xs $ys)
    (let $t (wave:cover $xs $ys)
       (if (wave:replay $xs $ys $t) (car-atom $t) Invalid)))
"""
    for start in range(0, len(panel), 12):
        batch = panel[start:start + 12]
        forms = [f"!(verdict {encode(xs)} {encode(ys)})" for xs, ys in batch]
        r.check(setup + "\n".join(forms), *(verdict(xs, ys) for xs, ys in batch),
                args=("--quiet",))


def replay(r):
    r.check((ROOT / "examples/relay/shared_read.metta").read_text(),
            *["(Reported test ((Report) (Sample)))"] * 3, "Unavailable",
            "(Reported test ((Report) (Sample) (Sample)))",
            "(Separates 0 (Test test ((Job) (Sample)) ((Sample)) ((Report) (Sample))))",
            "(Covers (0))", "True", "True", "False", "(Covers (0 0))", "(Covers (0))",
            "(Separates 0 (Test apply ((Lam (idx 0))) () ()))", args=("--quiet",))
    r.check("""
!(import! &self relay_waves)
!(bind! &u (quote ((Action a ((A)) ((B)) ((C))))))
!(bind! &v (quote ((Action a ((A) (B)) () ((B) (C))))))
!(wave:replay &u &v (quote (Covers (0))))
!(wave:replay &u &v (quote (Separates 0 (Test a ((A) (B)) () ((B) (C))))))
!(wave:replay &u &u (wave:cover &u &v))
!(wave:replay &u &u (quote (Covers (0 0))))
!(wave:replay &u &u (quote (Covers (bogus))))
!(wave:replay &u &u (quote (Covers (1))))
!(wave:replay &u &u (quote (Covers ())))
!(wave:replay &u &u (quote (Covers ($i))))
!(wave:replay &u &u (quote (Covers (0))))
!(wave:cover (quote ((Action apply ((fn x $z)) () ()))) ())
!(wave:cover (quote ((Action apply () skip ()))) ())
!(wave:replay &u &u (quote (Separates 1 bogus)))
!(wave:outcomes (quote (Requires x (Transform ((step one)
      (rule r (take (A)) (absent (B)) (make (Returned task 1 value)))) (observe Returned)))))
!(wave:outcomes (quote (Requires x (Transform ((step one)
      (rule r (take (A)) (read (B)) (make (Extra) (Returned task 1 value)))) (observe Returned)))))
!(wave:run (quote ((+ 3 4))) () (quote (Action test () () ((+ 1 4)))))
""", *["False"] * 8, "True", "(Outside actions)", "(Outside actions)", "False",
            "(Outside rule)", "(Outside rule)", "(Reported test ((+ 1 4) (+ 3 4)))",
            args=("--quiet",))


def projected(r):
    from check_sessions import SETUP, emit, options
    # In the left alternative the first request can use the copy
    # subsequently taken. The right branch never reads it first.
    p = ("spend", 0, 0, 1)
    complete = emit(("choose", ("look", 0, p, p), p))
    r.check(SETUP + f"""
!(import! &self relay_waves)
!(import! &self relay_path_frontier)
!(bind! &ask (station (quote {complete}) (quote {options(("pass", "veto"))})))
!(bind! &xs (wave:outcomes (session:compile lab &ask)))
!(bind! &ys (wave:outcomes (frontier:compile lab &ask)))
!(size-atom &xs)
!(size-atom &ys)
!(wave:replay &xs &ys (wave:cover &xs &ys))
!(wave:replay &ys &xs (wave:cover &ys &xs))
!(wave:replay &xs &ys (wave:cover &ys &xs))
!(car-atom (wave:cover &xs (cdr-atom &ys)))
""", "6", "2", "True", "True", "False", "Separates", args=("--quiet",))


def waves(r):
    replay(r)
    projected(r)
    experiments(r)
