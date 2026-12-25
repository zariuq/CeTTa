"""Count derivations for a calibrated panel, including input and startup.

Each factor chooses L or R once. All factors require the same calibration.
The enumerator materializes the proof, the generic observer reads the full
positive syntax, and the panel reader knows the input grammar in advance.
Costs on the last route are not a general evaluation bound.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]

PRELUDE = """!(import-as! &self evidence ev)
(= (bench:panel (Given $c) $xs) (if (ev:has $xs $c) 1 0))
(= (bench:panel (Both (Either (Given $i) (Given $j)) $more) $xs)
   (* (+ (if (ev:has $xs $i) 1 0) (if (ev:has $xs $j) 1 0))
      (bench:panel $more $xs)))
(= (bench:known $p $xs) (if (ev:cut $p $xs) (bench:panel $p $xs) Unknown))
(= (bench:enumerate $p $xs)
   (if (ev:cut $p $xs) (count (reify (ev:survives $p $xs))) Unknown))
"""


def panel(n, situation, route):
    proof = "(Given calibration)"
    live = ["calibration"]
    for i in range(n):
        proof = f"(Both (Either (Given L{i}) (Given R{i})) {proof})"
        if i or situation != "missing":
            live.append(f"L{i}")
        if situation == "all":
            live.append(f"R{i}")
    rows = " ".join(live)
    source = PRELUDE + f"!({route} (quote {proof}) (quote ({rows})))"
    answer = {"all": 2**n, "single": 1, "missing": 0}[situation]
    return source, f"[()]\n[{answer}]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("sites stock route instructions peak_KiB")
    for size, situation in [(0, "all"), (4, "all"), (8, "all"), (8, "missing"),
                            (8, "single"), (64, "all"), (128, "single")]:
        routes = ["ev:count", "bench:known"]
        if size <= 8:
            routes.append("bench:enumerate")
        samples = {key: [] for key in routes}
        for rep in range(args.repeat):
            for key in routes[::1 if rep % 2 == 0 else -1]:
                samples[key].append(measure(binary, *panel(size, situation, key)))
        for key, data in samples.items():
            print(size, situation, key, *(median(xs) for xs in zip(*data)), flush=True)


if __name__ == "__main__":
    main()
