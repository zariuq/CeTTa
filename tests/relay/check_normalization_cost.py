"""Check the full Normal rows of benchmarks/relay/normalize.metta and read OS counters."""
import argparse
import hashlib
from pathlib import Path
import statistics
import subprocess
import sys


BENCHMARKS = Path(__file__).resolve().parents[2] / "benchmarks/relay"
PROGRAM = BENCHMARKS / "normalize.metta"
sys.path.insert(0, str(BENCHMARKS))
from normalize import measure


def expected_answer(depth, width, used):
    value = "(succ " * (1 << depth) + "zero" + ")" * (1 << depth) if used else "zero"
    result = "zero"
    typ = "Nat"
    for _ in range(width):
        result = f"(Pair {value} {result})"
        typ = f"(Sigma Nat {typ})"
    return f"[()]\n[(Normal {typ} {result})]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if opts.repeat < 1:
        parser.error("--repeat must be positive")
    binaries = [p.resolve(strict=True) for p in opts.binaries]
    before = {p: hashlib.sha256(p.read_bytes()).digest() for p in [PROGRAM, *binaries]}
    for binary in binaries:
        print(binary.name, before[binary].hex())
        usage = subprocess.run([binary, "--quiet", "--lang", "relay", PROGRAM, "unknown"],
                               text=True, capture_output=True, timeout=15, check=True)
        if usage.stdout != "[(Usage tiny demand discard)]\n" or usage.stderr:
            raise ValueError(f"{binary.name} did not reject an unknown mode")
    print("workload binary instructions peak_KiB")
    for mode, depth, width, used in (("tiny", 2, 1, True),
                                    ("demand", 14, 1, True),
                                    ("discard", 15, 8, False)):
        expected = expected_answer(depth, width, used)
        samples = {b: [] for b in binaries}
        for i in range(opts.repeat):
            for binary in binaries[::1 if i % 2 == 0 else -1]:
                samples[binary].append(measure(binary, PROGRAM, expected, mode))
        for binary, results in samples.items():
            print(mode, binary.name, *(statistics.median(c) for c in zip(*results)))
    if any(hashlib.sha256(p.read_bytes()).digest() != stamp for p, stamp in before.items()):
        raise ValueError("the benchmark or a measured executable changed during the comparison")


if __name__ == "__main__":
    main()
