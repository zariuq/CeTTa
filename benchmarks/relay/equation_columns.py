#!/usr/bin/env python3
"""Compare scalar lookup and column evaluation on the same frozen algebra.

Both commands parse the same input, validate the signature, check closure
and display the number of laws and covered rows. The scalar client uses the
general equation evaluator; it never consults the live carrier during a law.
"""
import argparse
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter


ROOT = Path(__file__).resolve().parents[2]
LAWS = ROOT / "langdef/relay/math/Algebra.module"
PATHS = ROOT / "examples/relay/math/paths.metta"
REFERENCE = """
(= (scan $t $carrier $domain)
   (let* (((Theory $name $sorts $ops $eqs) $t)
          ((Carrier $label $space $bindings) $carrier)
          (Ok (algebra:finite-input $t $domain $label $bindings))
          ((ClosureOk $rows) (algebra:check-finite-closure $name $carrier $ops $domain))
          ($frozen (Table $label $domain $rows))
          ((Total $ec $n) (foldl-atom $eqs (Total 0 (size-atom $rows)) $st $eq
             (let* (((Total $count $total) $st)
                    ((EqOk $k) (algebra:check-finite-eq $frozen $domain $eq)))
                (Total (+ 1 $count) (+ $total $k))))))
     (CheckedFiniteModel $t $frozen (ModelStats $ec $n))))
"""


def experiment(n, checker):
    start = PATHS.read_text().split("!(let*")[0] + REFERENCE
    if n == 1:
        return start + f"""
!(algebra:model-stats ({checker}
    (quote (Theory "I" (X) () ((Eq "unit" (("x" X)) (Var "x") (Var "x")))))
    (Carrier "Tiny" &self ()) (quote (only))))""", "[(ModelStats 1 1)]"
    domains = {2: [0, 9], 4: [0, 1, 8, 9], 8: [i for i in range(16) if not i & 2],
               16: list(range(16))}
    indices = " ".join(map(str, domains[n]))
    return start + f"""
!(algebra:model-stats ({checker} &rig &model
     (map-atom (quote ({indices})) $i (index-atom &edges $i))))""", (
        f"[(ModelStats 11 {2 + 2*n*n + 4*n**3 + n*n + 6*n})]")


def measure(binary, n, checker):
    source, expected = experiment(n, checker)
    cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--", "/usr/bin/time", "-f",
           "%M,RSS,", binary, "--quiet", "--lang", "relay", "--relay-text", "laws", LAWS, "-e", source]
    start = perf_counter()
    p = subprocess.run(cmd, text=True, capture_output=True, check=True, cwd=ROOT, timeout=120)
    elapsed = perf_counter() - start
    if p.stdout.strip() != expected:
        raise ValueError((expected, p.stdout[:300]))
    instructions, = [int(s.split(",")[0]) for s in p.stderr.splitlines() if ",instructions:u," in s]
    rss, = [int(s.split(",")[0]) for s in p.stderr.splitlines() if ",RSS," in s]
    return instructions, rss, elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--sizes", type=int, nargs="+", default=[1, 2, 4, 8, 16])
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print("size checker instructions:u RSS(KiB) seconds")
    for n in args.sizes:
        for checker in (["scan"] if n < 16 else []) + ["algebra:check-finite-model"]:
            runs = [measure(binary, n, checker) for _ in range(args.runs)]
            ins, rss, sec = map(median, zip(*runs))
            print(n, checker, ins, rss, f"{sec:.4f}", flush=True)


if __name__ == "__main__":
    main()
