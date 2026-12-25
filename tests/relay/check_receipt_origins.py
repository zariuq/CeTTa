#!/usr/bin/env python3
"""Exercise matched and mismatched MM0 bases in one running Relay program."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_proof_documents import ROOT


def loaded(path):
    with path.open("rb") as f:
        header = f.read(16)
    if header[:5] != b"MM0B\x01":
        raise ValueError(f"{path.name}: expected MM0 base")
    terms, statements = struct.unpack_from("<II", header, 8)
    return f"(Loaded {header[5]} {terms} {statements})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--compare", type=Path, help="another incompatible Lean base directory")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    left = ROOT / "lib/proof"
    right = args.compare.resolve(strict=True) if args.compare else left
    wrong = ROOT / "tests/mm0/fixtures/hol.mm0"
    grants = []
    for side, base, other in [("left", left, right), ("right", right, left)]:
        grants.extend(["--relay-input", side + "-bits", base / "Lean.mmb",
                       "--relay-input", side + "-spec", base / "Lean.mm0",
                       "--relay-input", side + "-wrong", other / "Lean.mm0" if args.compare else wrong])
    a, b = loaded(left / "Lean.mmb"), loaded(right / "Lean.mmb")
    want = ["[()]", f"[(Origins {a} {b} (EqualStatements True) (SameDeclaration false) (Repeat true))]"]
    env = dict(os.environ, PATH="")
    for key in ("CETTA_CHECK", "CETTA_CHECK_REPORT"):
        env.pop(key, None)
    proc = subprocess.run([binary, "--lang", "relay", *grants, "examples/relay/receipt_origins.metta"],
                          cwd=ROOT, env=env, capture_output=True, text=True, timeout=60, check=True)
    if proc.stderr or proc.stdout.splitlines() != want:
        raise AssertionError((proc.stdout, proc.stderr))
    print("PASS: MM0 refusal, clean retry and distinct origins", a, b)


if __name__ == "__main__":
    main()
