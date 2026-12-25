"""Cost of requesting the same checked explanation with and without term sharing.

Compare whole processes, including importing and forming the declaration
block, discovering a proof, checking the requested conclusion, reading the
assignments and checking the position in the frozen module.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]


def question(length, index):
    tails = ["(nil Nat)"]
    for _ in range(length):
        tails.insert(0, f"(cons Nat zero {tails[0]})")
    proof = f"(first-at Nat zero {tails[index + 1]})"
    for j in reversed(range(index)):
        proof = f"(past-one Nat zero zero {tails[j+1]} {proof})"
    return proof, tails[0]


def source(length, index, mode):
    proof, cells = question(length, index)
    return f"""!(import! &self nat)
!(import! &self lists (cons nil))
!(import! &self occurs (first-at Occurs past-one position-of))
!(import-as! &self mathematics math)
!(import! &self family)
!(bind! &s (math:freeze))
!(case (family:{mode} &s Occurs (quote {proof}) (quote (Occurs Nat zero {cells})) 2500000)
   (((FamilyRead $ids (Readings $t (Evidence Dependent $goal $p $a)
       (Judged $sig (type:check $x $type) (Checked (Occurs Nat zero $xs)))))
      (case (module:query &s (quote (type:normal (Ref position-of Nat zero $xs $x))))
        (((Answers ((Normal Nat $j))) (Position (nat:read $j)))
         ($bad $bad))))
    ($issue (Incomplete (car-atom $issue)))))
"""


def small(mode):
    op = "explain" if mode == "compare" else "shared"
    return f"""!(import! &self theory)
!(car-atom (theory:{op} Dependent (quote (has zero Nat)) 2500000))
"""

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("cells position mode instructions peak_KiB")
    for n, i in [(0, 0), (1, 0), (4, 3), (16, 0), (16, 15), (32, 31)]:
        expected = "[()]\n" * 6 + f"[(Position {i})]\n" if n else "[()]\n[Evidence]\n"
        samples = {key: [] for key in ["compare", "shared"]}
        for rep in range(args.repeat):
            for mode in list(samples)[::1 if rep % 2 == 0 else -1]:
                program = source(n, i, mode) if n else small(mode)
                samples[mode].append(measure(binary, program, expected))
        for mode, data in samples.items():
            print(n, i, mode, *(median(xs) for xs in zip(*data)), flush=True)


if __name__ == "__main__":
    main()
