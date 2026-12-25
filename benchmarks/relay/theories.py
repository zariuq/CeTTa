"""Cost of checking a question, including independent reconstruction of the answer.

All paths execute the same Transform discovery and pinned replay. Two
separate calls compare with doing both under one prepared question.
The full-table control changes only how the input ports are obtained.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]


def programs():
    src = (ROOT / "lib/relay_theory.metta").read_text()
    start = src.index("(= (theory:request ")
    body = src[start:src.index("; A discovery", start)]
    compact = "(theory:records (theory:modes $name))"
    if body.count(compact) != 1:
        raise ValueError("the mode inspection control needs updating")
    full = body.replace("theory:request", "full:request").replace(compact, "(theory:forms $name)")
    cases = (ROOT / "tests/relay/theory_cases.metta").read_text()
    return cases + full + """
(= (run:whole $p $q) (full:request $p $q 60000 Check))
(= (run:shared $p $q) (theory:check $p $q 60000))
(= (run:separate $p $q)
   (case (theory:derive $p $q 60000)
       (((Derived $n $goal $proof) (theory:replay $p $q $proof 60000))
        ($other $other))))
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("profile size route instructions peak_KiB")
    prelude = programs()
    for profile, n in [("Shared", 1), ("Dependent", 36), ("HOTG", 25)]:
        rows = "((car-atom (across Shared)))" if n == 1 else f"(across {profile})"
        expected = "[()]\n" * prelude.count("!(import") + f"[(Reports {n} True)]\n"
        samples = {key: [] for key in ["whole", "separate", "shared"]}
        for rep in range(args.repeat):
            for key in list(samples)[::1 if rep % 2 == 0 else -1]:
                source = prelude + f"""
!(let $rows {rows}
    (Reports (size-atom $rows)
       (foldl-atom $rows True $ok $q
          (and $ok (== (run:{key} {profile} $q) (Checked {profile}))))))
"""
                samples[key].append(measure(binary, source, expected))
        for key, data in samples.items():
            print(profile, n, key, *(median(xs) for xs in zip(*data)), flush=True)


if __name__ == "__main__":
    main()
