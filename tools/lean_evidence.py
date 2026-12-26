#!/usr/bin/env python3
"""Stream higher-order MeTTa proofs to leanEvidence, optionally writing a verified MMB receipt."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def prepare_library(package, work):
    """Join the theory of the receipts from its layers and compile it, independently
    of the submitted proof."""
    lib = subprocess.run(["mm0-rs", "join", "natops.mm0"], cwd=package.parents[1] / "metta/mm0/lean",
                         capture_output=True, text=True, check=True).stdout
    (work / "base.mm1").write_text(lib)
    base = work / "base.mmb"
    subprocess.run(["mm0-rs", "compile", "-W", "base.mm1", base], cwd=work, check=True)
    subprocess.run(["mm0-c", base], input=lib, text=True, cwd=work, check=True)
    return base, lib


def claim_count(work):
    """Count just the public declarations appended to the fixed MM0 library."""
    with (work / "statements.mm0").open(encoding="utf-8") as statements:
        return sum(line.startswith("theorem ") for line in statements)


def evaluate(binary, package, source, budget, policy, directory, work):
    """Check each packet as CeTTa evaluates the declaration."""
    producer = package / ".lake/build/bin/leanEvidence"
    require(producer.is_file(), "build leanEvidence in the Lean package")
    path = "-" if source == "-" else Path(source).resolve(strict=True)
    command = [producer, *(["--open"] if policy == "open" else []), "--live", binary, str(budget), path]
    if directory:
        base, library = prepare_library(package, work)
        proof, spec = work / "proof.mmb", work / "statements.mm0"
        steps = work / "applications.ndjson"
        command.extend((base, proof, spec, steps))
    code = subprocess.run(command, cwd=ROOT).returncode
    if code or not directory:
        return code if code in (0, 1, 2) else 3
    require(spec.read_text().startswith(library), "the statements are not those of this theory")
    with spec.open("rb") as reference:
        subprocess.run(["mm0-c", proof], stdin=reference, cwd=work, check=True)
    directory.mkdir()
    for item in (proof, spec, steps):
        shutil.copyfile(item, directory / item.name)
    with proof.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    count = claim_count(work)
    if count:
        print("MM0 verified", count, "public claims,", proof.stat().st_size, "bytes", digest)
    else:
        print("MM0 library verified, 0 public claims. Admission checked separately.", digest)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="CeTTa executable")
    parser.add_argument("mettapedia", type=Path, help="MeTTapedia checkout")
    parser.add_argument("source", help="lean4export NDJSON file or - for stdin")
    parser.add_argument("--policy", choices=("sealed", "open"), default="sealed")
    parser.add_argument("--work", type=int, default=160000000, help="work per judgment")
    parser.add_argument("--mmb", type=Path, help="new directory for verified MM0 output")
    args = parser.parse_args()
    if args.work < 0:
        parser.error("work must be nonnegative")
    if args.mmb and args.mmb.exists():
        parser.error("output directory already exists")
    with tempfile.TemporaryDirectory() as tmp:
        return evaluate(args.binary.resolve(strict=True), args.mettapedia.resolve(strict=True) / "lean/mettapedia",
                        args.source, args.work, args.policy, args.mmb, Path(tmp))


if __name__ == "__main__":
    sys.exit(main())
