#!/usr/bin/env python3
"""Check the direct and named MeTTa programs and collect whole-process counters."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import subprocess
import sys

BENCH = Path(__file__).resolve().parents[2] / "benchmarks/relay"
sys.path.insert(0, str(BENCH))
from normalize import measure


def emitted(binary, depth, uses):
    run = subprocess.run([binary, "--quiet", "--lang", "relay", BENCH / "declarations.metta",
                          "emit", str(depth), str(uses)], text=True, capture_output=True,
                         check=True, timeout=60)
    if run.stderr:
        raise ValueError(run.stderr[:160])
    direct, named = json.loads(run.stdout)
    if (direct.partition("!")[0] != named.partition("!")[0] or
            any(code.count("(type:infer ") != uses for code in (direct, named)) or
            direct.count("(Refl ") != uses + 1 or named.count("(Ref proof)") != uses):
        raise ValueError("unexpected declaration or use")
    return direct, named


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 150])
    parser.add_argument("--uses", type=int, nargs="+", default=[1, 32])
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if min(opts.sizes) < 0 or min(opts.repeat, *opts.uses) < 1:
        parser.error("nonnegative sizes and positive counts required")
    binaries = [p.resolve(strict=True) for p in opts.binaries]
    for binary in binaries:
        print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("depth uses operand binary instructions peak_KiB")
    for n in opts.sizes:
        for uses in opts.uses:
            programs = emitted(binaries[0], n, uses)
            expected = "[(Typed Nat)]\n" * uses
            data = {(b, shared): [] for b in binaries for shared in (False, True)}
            for i in range(opts.repeat):
                for pair in list(data)[::1 if i % 2 == 0 else -1]:
                    binary, shared = pair
                    data[pair].append(measure(binary, programs[shared], expected))
            for (binary, shared), samples in data.items():
                print(n, uses, "proof" if shared else "direct", binary.name,
                      *(median(c) for c in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
