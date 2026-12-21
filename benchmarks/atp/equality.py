#!/usr/bin/env python3
"""Measure the bounded unit-equality search on the entire exploratory list."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("tptp", type=Path)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--cases", type=Path, default=Path(__file__).with_name("equality.txt"))
    parser.add_argument("--lang", choices=["petta", "he"], default="petta")
    args = parser.parse_args()
    if args.rounds < 0:
        parser.error("Choose a nonnegative number of rounds")
    root = args.tptp.resolve()
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(["problem", "dialect", "rounds", "result", "proof_steps", "elapsed_ms"])
    for problem in args.cases.read_text().split():
        path = root / "Problems" / problem[:3] / (problem + ".p")
        context = f'{json.dumps(str(path))} (TPTP:LibraryRoot {json.dumps(str(root))})'
        program = f"""!(import! &self ./examples/atp/equality.metta)
!(let $p (eu:prove {context} {args.rounds})
   (case $p
     (((UnitRefutation $_digest $_clash (Derived (EqProof $steps $_root)))
        (Verified (size-atom $steps)))
      ($other $other))))"""
        start = time.perf_counter_ns()
        result = subprocess.run([args.binary.resolve(), "--lang", args.lang, "--profile", "extended",
                                 "-e", program], check=True, text=True, capture_output=True, cwd=ROOT)
        elapsed = (time.perf_counter_ns() - start) / 1e6
        lines = result.stdout.splitlines()
        expected = "true" if args.lang == "petta" else "[()]"
        if result.stderr or len(lines) != 2 or lines[0] != expected:
            raise RuntimeError((problem, result.stderr[:240], result.stdout[:240]))
        answer = lines[1].removeprefix("[").removesuffix("]")
        proof = re.fullmatch(r"\(Verified (\d+)\)", answer)
        miss = re.fullmatch(r"\(NoUnitRefutation (Limited|Fixed)\)", answer)
        if not (proof or miss):
            raise RuntimeError((problem, answer[:240]))
        writer.writerow([problem, args.lang, args.rounds, "checked" if proof else miss[1],
                         proof[1] if proof else "", f"{elapsed:.3f}"])
        sys.stdout.flush()


if __name__ == "__main__":
    main()
