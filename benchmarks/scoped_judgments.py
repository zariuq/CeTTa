"""Measure native scoped reads, checking proof multiplicity and binder depth.

Run with a CeTTa executable. Optionally add --baseline PATH to check an
earlier build or --instructions to count retired user instructions with perf.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile
import time


def registry(size, depth, shared_head=False):
    body = "(x. " * depth + "x" + ")" * depth
    # In the second layout, selecting a head alone cannot rule out any
    # candidate. The first rigid argument distinguishes the registrations.
    other, key = ("Seed", "Selected ") if shared_head else ("Noise", "")
    noise = "".join(f"({other} {i} {body})\n" for i in range(size))
    return f"""(native-binder lam)
(Seed {key}A)
(Seed {key}A)
(Seed {key}B)
{noise}(mode ask (in) (out $x))
(mode missing (in $x))
(mode exists (in $x))
(infer seed (read (Seed {key}$x)) --- (ask $x))
(infer seed2 (read (Seed {key}$x)) --- (ask $x))
(infer existing (read (Seed {key}$x)) --- (exists $x))
(infer absent-seed (absent (exists $x)) --- (missing $x))
(query ask)
(query missing C)
"""


def closure(depth):
    body = "".join(f"(x{i}. " for i in range(depth))
    body += f"(Pair x0 x{depth - 1})" + ")" * depth
    return f"""(native-binder lam)
(Stored {body})
(mode fetch (in) (out $value))
(infer value (read (Stored $value)) --- (fetch $value))
(query fetch)
"""


def check(text, size, depth, cut):
    if not size:
        result = "(lam " * depth + f"(Pair ^{depth - 1} ^0)" + ")" * depth
        if f"(answer fetch (arguments {result}) " not in text or "(queried fetch answered)" not in text:
            raise ValueError(f"captured the wrong scope at depth {depth}: {text}")
        return
    if cut:
        if "(queried ask incomplete)" not in text:
            raise ValueError(f"premature completion at budget {cut}: {text}")
        if cut <= 7 and "(queried missing incomplete)" not in text:
            raise ValueError(f"incomplete read used as absence at budget {cut}: {text}")
        return
    answers = re.findall(r"^\(answer ask \(arguments (\w+)\)", text, re.M)
    proofs = re.findall(r"^\(evidence \d+ (seed2?) ", text, re.M)
    if (answers != ["A", "B"] or proofs != ["seed"] * 3 + ["seed2"] * 3 or
            "(queried ask answered)" not in text or "(queried missing answered)" not in text):
        raise ValueError(f"unexpected answers or proof history: {text}")


def measure(binary, source, cut, instructions):
    cmd = [binary, "--lang", "tcalc", "--space-engine", "native",
           "--profile", f"budget={cut or 10_000_000}", source]
    counts = source.with_suffix(".counts")
    if instructions:
        cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "-o", counts, "--", *cmd]
    start = time.perf_counter_ns()
    run = subprocess.run(cmd, capture_output=True, text=True, check=True)
    elapsed = time.perf_counter_ns() - start
    if instructions:
        counter = re.search(r"^(\d+),,instructions:u,", counts.read_text(), re.M)
        if not counter:
            raise RuntimeError(counts.read_text())
        elapsed = int(counter[1])
    return (run.stdout, run.stderr), elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--instructions", action="store_true")
    parser.add_argument("--shared-head", action="store_true",
                        help="use one outer constructor and discriminate by its first argument")
    args = parser.parse_args()
    unit = "instructions" if args.instructions else "ns"
    print("noise depth budget", f"baseline_{unit}" if args.baseline else "", unit)
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "reads.tcalc"
        for size, depth in [(100, 2), (1000, 2), (5000, 2), (1000, 16), (1000, 64),
                            (0, 2), (0, 16), (0, 64)]:
            source.write_text(registry(size, depth, args.shared_head) if size else closure(depth))
            for cut in ((1, 7, 2 * size + 3, 0) if size else (0,)):
                before = ""
                if args.baseline:
                    expected, before = measure(args.baseline.resolve(), source, cut, args.instructions)
                actual, after = measure(args.binary.resolve(), source, cut, args.instructions)
                check(actual[0], size, depth, cut)
                if args.baseline and actual != expected:
                    raise ValueError(f"changed observation at {(size, depth, cut)}")
                print(size, depth, cut or "full", before, after)


if __name__ == "__main__":
    main()
