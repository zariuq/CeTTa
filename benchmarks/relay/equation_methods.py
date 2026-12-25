#!/usr/bin/env python3
"""Compare three native integer realizations of one two-clause recursion.

Each sample is a process, including startup, compilation, application,
and result observation. The generated option also loads the equation
translator, admits the induction definition and reviews its local plan.
The optional external validation service is not included.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


DOCUMENT = """(Source
  (Record (: rec.double (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.double zero $x) (succ $x)))
  (Record (= (rec.double (succ $k) $b) (rec.double $k (rec.double $k $b)))))"""


def workload(mode, depth, calls, *, phase=None):
    if mode == "summary":
        steps = ["!(import-as! &self equations eqs) !(import-as! &self affine aff)",
                 f"!(bind! &m (eqs:install (quote {DOCUMENT})))",
                 "!(bind! &p (aff:prepare &m 3))",
                 "!(aff:review &m 3 (aff:plan &p))"]
        setup = ["[()]"] * 4 + ["[matches]"]
        if phase is not None:
            return "\n".join(steps[:phase]), "\n".join(setup[:phase]) + "\n"
        source = "\n".join(steps)
        op, stats = "aff:apply", "aff:stats"
    else:
        if mode == "calls":
            equation = """(= (nest $n $x)
    (if (<= $n 0) (+ $x 1) (nest (- $n 1) (nest (- $n 1) $x))))"""
            root = "(nest n 3)"
        elif mode == "hand":
            equation = """(= (double-offset $n $b)
    (if (<= $n 0) (+ 3 $b) (double-offset (- $n 1) (+ $b $b))))"""
            root = "(double-offset n 1)"
        else:
            raise ValueError(mode)
        source = f"{equation}\n!(bind! &p (method:prepare (fn n {root})))"
        setup = ["[()]"]
        op, stats = "App", "method:stats"
    # Alternate the depth: retaining one answer is not enough.
    inputs = [max(0, depth - i%2) for i in range(calls)]
    requests = [f"!({op} &p {n})" for n in inputs]
    answers = [f"[{3 + 2**n}]" for n in inputs]
    code = "\n".join([source, *requests, f"!({stats} &p)"])
    expected = "\n".join([*setup, *answers, f"[(Executions {calls} 0 0 native)]", ""])
    return code, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--baseline", type=Path,
                        help="also measure identical generated workloads with this binary")
    parser.add_argument("--phases", action="store_true", help="measure cumulative setup")
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 12, 18, 20])
    parser.add_argument("--calls", type=int, default=4)
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if min(opts.sizes) < 0 or min(opts.calls, opts.repeat) < 1:
        parser.error("nonnegative depths and positive counts required")
    binaries = {"current": opts.binary.resolve(strict=True)}
    if opts.baseline:
        binaries["prior"] = opts.baseline.resolve(strict=True)
    for label, binary in binaries.items():
        print(label, binary.name, sha256(binary.read_bytes()).hexdigest())

    def compare(n, count, tasks):
        data = {key: [] for key in tasks}
        for i in range(opts.repeat):
            for key in list(data)[::1 if i%2 == 0 else -1]:
                data[key].append(measure(binaries[key[0]], *tasks[key]))
        for key, samples in data.items():
            print(n, count, *key, *(median(c) for c in zip(*samples)), flush=True)

    print("depth calls build implementation instructions peak_KiB")
    if opts.phases:
        compare("-", 0, {(label, name): workload("summary", 0, 0, phase=i)
                         for i, name in enumerate(("import", "install", "prepare", "review"), 1)
                         for label in binaries})
    for n in opts.sizes:
        compare(n, opts.calls, {(label, mode): workload(mode, n, opts.calls)
                                for mode in ("calls", "summary", "hand")
                                for label in binaries if label == "current" or mode == "summary"})


if __name__ == "__main__":
    main()
