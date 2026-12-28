"""Named declaration interfaces: one proof per request or per abstract pair?

The expected observations are computed from the question generator.
Both paths check the sources and restored destinations in the same
module. The equal-shape workload changes constructor names. The
distinct workload also changes the literal, preventing reuse.
"""
import argparse
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]


def problem(n, distinct):
    low = "(Id (Sort 0) Nat Nat)"
    wide = "(Id (Sort 1) Nat Nat)"
    ctor = f"(Pi p {wide} (Pi value Nat (Panel p)))"
    declarations, calls, answers = [], [], []
    value = "zero"
    for i in range(n):
        tag = f"bit{i}"
        declarations.append(f"({tag} {ctor})")
        calls.append(f"(Has (fn p {low} ({tag} p {value})) (Pi p {low} (Panel p)))")
        answers.append(f"(Normal (Panel (Refl Nat)) ({tag} (Refl Nat) {value}))")
        if distinct:
            value = f"(succ {value})"
    source = f"""
(: Panel (Inductive 1 (Pi p {wide} (Sort 0))
   (Constructors {' '.join(declarations)})))
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &calls (quote ({' '.join(calls)})))
(= (observations $rows)
   (map-atom $rows (Translation $key $slots $src (Has $t $a) $proof)
      (type:normal (App (Ann $a $t) (Refl Nat)))))
"""
    return source, "(" + " ".join(answers) + ")"


SCALAR = "(map-atom &calls $q (interface:translate-one &m $q 500000))"
BATCH = "(interface:batch &m &calls 500000)"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat <= 0:
        parser.error("--repeat must be positive")
    binary = args.binary.resolve(strict=True)
    print("heads distinct_questions policy instructions peak_KiB")
    for n, distinct in [(1, False), (4, False), (8, False), (16, False), (8, True)]:
        k = n if distinct else 1
        setup, observations = problem(n, distinct)
        pre = "[()]\n" * 4
        # Compare complete stamped outputs, before timing only the
        # application of the restored functions to the same witness.
        measure(binary, setup + f"""
!(let (Translations (Selections $k) $rows) {BATCH}
    (Agreement $k (== $rows {SCALAR})))
""", pre + f"[(Agreement {k} True)]\n")
        methods = {
            "independent": f"!(observations {SCALAR})",
            "factored": f"!(let (Translations (Selections {k}) $rows) {BATCH} (observations $rows))",
        }
        samples = {key: [] for key in methods}
        for rep in range(args.repeat):
            for key in (reversed(methods) if rep % 2 else methods):
                samples[key].append(measure(binary, setup + methods[key], pre + f"[{observations}]\n"))
        for key, rows in samples.items():
            print(n, k, key, *(median(column) for column in zip(*rows)), flush=True)


if __name__ == "__main__":
    main()
