"""Questions still owed after evidence is added, dropped, or retried."""
import argparse
from itertools import combinations
from pathlib import Path
import random

from transport_support import ROOT, S, check, parse_row, run


PROGRAM = """
!(import! &self cuts)

(= (finish $state)
    (case $state
      (((Agenda Done $gaps $proofs) (Result $proofs $gaps))
       ($more (finish (cuts:gap $state))))))

(= (skipped $state $n)
    (case $state
      (((Agenda Done $gaps $proofs) $state)
       ($more (if (== $n 0) $state (skipped (cuts:gap $state) (- $n 1)))))))

; A complete small solver: return the first support allowed by this cut.
(= (solve $db $state)
    (case $state
      (((Agenda Done $gaps $proofs) (Result $proofs $gaps))
       ((Agenda (Ask $omit $stack) $gaps $proofs)
          (let $open (filter-atom $db $s (== (intersection-atom $s $omit) ()))
            (solve $db (if (== $open ()) (cuts:gap $state)
                          (cuts:via $state (car-atom $open)))))))))

(= (compare ($initial $new $n))
   (let* (($first (cuts:begin $initial))
          ($later (cuts:revise (skipped $first $n) $new)))
      (Answers (finish $first) (finish $later) (solve $new (cuts:begin ())))))
"""


def parts(items):
    return [frozenset(s) for i in range(len(items) + 1) for s in combinations(items, i)]


def minimal(rows):
    return {s for s in rows if not any(t < s for t in rows)}


def minimal_cuts(names, family):
    return minimal([c for c in parts(names) if all(c & support for support in family)])


def sexpr(values):
    return "(" + " ".join(values) + ")"


def show(family):
    return sexpr(sexpr(sorted(s)) for s in family)

def sets(rows):
    result = {frozenset(x.text for x in row) for row in rows}
    check(len(result) == len(rows) and sum(map(len, result)) == sum(map(len, rows)), rows)
    return result


def compare(binary, names, samples):
    for start in range(0, len(samples), 32):
        batch = samples[start:start + 32]
        args = sexpr(f"({show(a)} {show(b)} {n})" for a, b, n in batch)
        row, = run(binary, PROGRAM + f"!(map-atom (quote {args}) $p (compare $p))")
        for given, results in zip(batch, parse_row(row), strict=True):
            old, new, _ = given
            check(results[0] == S("Answers") and len(results) == 4, results)
            for i, (tag, supports, gaps) in enumerate(results[1:]):
                family = new if i else old
                returned = sets(supports)
                check(tag == S("Result") and returned <= set(family), (given, results))
                if i < 2:
                    check(returned == set(family), (given, results))
                else:
                    check(minimal(family) <= returned, (given, results))
                check(sets(gaps) == minimal_cuts(names, family), (given, results))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    names = "abc"
    families = [sorted(f, key=lambda x: (len(x), sorted(x)), reverse=True) for f in parts(parts(names))]
    # A permutation visits every family both before and after revision.
    samples = [(f, families[(i * 13 + 19) % len(families)], i % 4) for i, f in enumerate(families)]
    compare(binary, names, samples)
    rng = random.Random(127)
    choices = parts("abcde")[1:]
    mixed = [(rng.sample(choices, 7), rng.sample(choices, 6), rng.randrange(7)) for _ in range(48)]
    compare(binary, "abcde", mixed)
    print(f"PASS: {len(samples)} support families, {len(mixed)} larger edits and complete solver comparisons")


if __name__ == "__main__":
    main()
