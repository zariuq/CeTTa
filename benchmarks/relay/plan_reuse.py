"""Measure retained-method cost across irrelevant theory edits (Linux perf).

This is a sensitivity test for the size of the register expression, not a
claim that a sum of scalar weights is the best way to implement a score.
"""
from argparse import ArgumentParser
import os
from pathlib import Path
from statistics import median
import subprocess


def trial(binary, size, steps):
    expr = "x"
    for k in range(size):
        expr = f"(+ (* x {k}) {expr})"
    source = f"""!(bind! &m (method:prepare (fn x {expr})))
    !(foldl-atom (range-atom 0 {steps}) 0 $n $j
      (let* (($_ (if (== (% $j 2) 0)
                   (add-atom &self (= (irrelevant $x) $x))
                   (remove-atom &self (= (irrelevant $x) $x))))
             ($value (App &m 2)))
        (if (== $value {2+size*(size-1)}) (+ 1 $n) $n)))
    !(method:stats &m)"""
    cmd = ["perf", "stat", "-x", ";", "-e", "instructions:u", str(binary),
           "--quiet", "--lang", "relay", "-e", source]
    result = subprocess.run(cmd, check=True, text=True, capture_output=True,
                            env=dict(os.environ, LC_ALL="C", CETTA_PREPARED_PURE_DEBUG="0"))
    if result.stdout.strip() != f"[{steps}]\n[(Executions {steps} 0 {steps} native)]":
        raise AssertionError((size, steps, result.stdout))
    return int(result.stderr.split(";")[0])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--sizes", nargs="+", type=int, default=[1, 8, 64, 256])
    parser.add_argument("--pairs", type=int, default=5)
    parser.add_argument("--steps", type=int, default=100)
    args = parser.parse_args()
    if min(*args.sizes, args.steps, args.pairs) <= 0:
        parser.error("use positive sizes, pairs and steps")
    binaries = [p.resolve(strict=True) for p in (args.baseline, args.binary)]
    print("terms\tbaseline/edit\tcandidate/edit\tratio\tbaseline/full\tcandidate/full")
    for size in args.sizes:
        marginal, whole = [[], []], [[], []]
        for k in range(args.pairs):
            for i in [k % 2, 1-k % 2]:
                start = trial(binaries[i], size, 1)
                full = trial(binaries[i], size, args.steps+1)
                whole[i].append(full)
                marginal[i].append((full-start)/args.steps)
        a, b = map(median, marginal)
        print(f"{size}\t{a:.0f}\t{b:.0f}\t{a/b:.2f}\t{median(whole[0])}\t{median(whole[1])}")


if __name__ == "__main__":
    main()
