#!/usr/bin/env python3
"""Measure a length-preserving optimization, including the cost of review.

The intermediate objects are closures. Calls alternate between
two vectors to distinguish retaining a method from saving its answer.
The reference calculates output elements from the input list, not by
normalizing Relay terms. Every measured command includes startup,
library loading, preparation, calls and printing the answers.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def numeral(n):
    return "(succ "*n + "zero" + ")"*n


def vector(values):
    result = "(vectors::Nil Nat)"
    for i, x in enumerate(reversed(values)):
        result = f"(vectors::Cons Nat {numeral(i)} {numeral(x)} {result})"
    return result


def workload(n, calls, mode):
    length = numeral(n)
    inputs = [[(i + phase) % 3 for i in range(n)] for phase in (0, 1)]
    code = ["""!(import! &self vectors (Vec))
!(import! &self vmap)
!(bind! &pass (vmap:plan Nat (Pi n Nat Nat) Nat
    (quote (fn n (fn ignored (succ n)))) (quote (fn f (App f zero)))))""", f"!(bind! &n {length})"]
    code.extend(f"!(bind! &v{i} (quote {vector(items)}))" for i, items in enumerate(inputs))
    if mode == "installed":
        code.append("!(bind! &worker (vmap:install &pass))")
    expected = ["[()]"] * (len(code) + 2)
    for i in range(calls):
        ref = f"&v{i%2}"
        if mode == "installed":
            expr = f"(let (Answers ($answer)) (vmap:run &worker &n {ref}) $answer)"
        elif mode == "review":
            expr = f"(vmap:observe result &pass &n {ref})"
        elif mode == "source":
            expr = f"""(let* (($t (vmap:observe source &pass zero ())) ($n &n) ($xs {ref}))
                (type:normal (App (App (Ann (Pi k Nat (Pi x (Vec Nat k) (Vec Nat k))) $t) $n) $xs)))"""
        else:
            raise ValueError(mode)
        code.append("!" + expr)
        output = vector([x+1 for x in inputs[i%2]])
        expected.append(f"[(Normal (vectors::Vec Nat {length}) {output})]")
    return "\n".join(code), "\n".join(expected) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 24, 72])
    parser.add_argument("--calls", type=int, default=8)
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if min(opts.sizes) < 0 or min(opts.calls, opts.repeat) < 1:
        parser.error("nonnegative sizes and positive counts required")
    binaries = [p.resolve(strict=True) for p in opts.binaries]
    for binary in binaries:
        print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("length calls binary policy instructions peak_KiB")
    for n in opts.sizes:
        data = {(b, m): [] for b in binaries for m in ("source", "review", "installed")}
        for i in range(opts.repeat):
            for pair in list(data)[::1 if i % 2 == 0 else -1]:
                binary, mode = pair
                source, expected = workload(n, opts.calls, mode)
                data[pair].append(measure(binary, source, expected))
        for (binary, mode), samples in data.items():
            print(n, opts.calls, binary.name, mode,
                  *(median(c) for c in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
