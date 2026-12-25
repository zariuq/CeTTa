#!/usr/bin/env python3
"""Check independently versioned HE (he-dtt) and Prime lanes.

A case without an HE source is a Prime case alone."""

from __future__ import annotations

import csv
import difflib
import re
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
CASES = ROOT / "tests/prime/crossdialect/cases.tsv"


def run(binary: Path, *args: str) -> str:
    completed = subprocess.run(
        [str(binary), *args],
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if completed.returncode != 0:
        raise RuntimeError(
            f"exit {completed.returncode}: {completed.stdout[-2000:].strip()}"
        )
    return completed.stdout.rstrip("\n")


def expected(path: str) -> str:
    return (ROOT / path).read_text().rstrip("\n")


def numbered(output: str) -> str:
    """The output with its renamed variables numbered as they first occur: the
    identity printed after a name tells variables apart and is no answer."""
    names: dict[str, str] = {}
    return re.sub(r"(\$[^\s()#]+)#\d+",
                  lambda m: names.setdefault(m[0], f"{m[1]}#{len(names) + 1}"), output)


def show_difference(lane: str, golden: str, actual: str) -> None:
    print(f"  {lane} output differs from its golden")
    lines = list(difflib.unified_diff(
        golden.splitlines(), actual.splitlines(),
        fromfile="expected", tofile="actual", n=1,
    ))
    for line in lines[:16]:
        print("  " + line[:500])
    if len(lines) > 16:
        print("  ...")


def main() -> int:
    binary = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "cetta"
    if not binary.is_file():
        print(f"FAIL: missing CeTTa binary {binary}", file=sys.stderr)
        return 2

    failures = 0
    passed = 0
    identity_boundary_seen = False
    with CASES.open(newline="") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))

    for row in rows:
        source = row["source"]
        # Native declarations retain their binders and formed universes. An HE
        # annotation/scheme is not implicitly a declaration in that calculus.
        prime_source = row.get("prime_source") or source
        he_expected_path = row["he_expected"]
        prime_expected_path = row["prime_expected"]
        has_he = bool(source and he_expected_path and he_expected_path != "-")
        if has_he and he_expected_path == prime_expected_path:
            print(f"FAIL: {row['id']}: lanes share one golden path")
            failures += 1
            continue

        try:
            he = numbered(run(binary, "--profile", "he-dtt", "--lang", "he", source)) if has_he else None
            prime = numbered(run(binary, "--lang", "prime", prime_source))
            he_golden = numbered(expected(he_expected_path)) if has_he else None
            prime_golden = numbered(expected(prime_expected_path))
        except (OSError, RuntimeError) as error:
            print(f"FAIL: {row['id']}: {error}")
            failures += 1
            continue

        ok = he == he_golden and prime == prime_golden
        if row["id"] == "language-identity":
            identity_boundary_seen = True
            ok = ok and he != prime

        lanes = "independent lanes" if has_he else "Prime lane"
        if ok:
            print(f"PASS: {row['id']} ({lanes})")
            passed += 1
        else:
            print(f"FAIL: {row['id']} ({lanes})")
            if he != he_golden:
                show_difference("HE", he_golden, he)
            if prime != prime_golden:
                show_difference("Prime", prime_golden, prime)
            if row["id"] == "language-identity" and he == prime:
                print("  Prime-only judgments collapsed into the HE lane")
            failures += 1

    if not identity_boundary_seen:
        print("FAIL: missing executable Prime language-identity boundary")
        failures += 1

    # GNU make executes recursive-marked and '+' recipes even under -n.
    # A target-specific no-op shell also covers prerequisite recipes, while
    # leaving parse-time build configuration discovery unchanged. This checks
    # the expanded prerequisite recipes; nested submakes are not executed.
    make_result = subprocess.run(
        ["make", "-n", "--eval=test-prime: SHELL := /bin/true", "test-prime"],
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if make_result.returncode != 0:
        print("FAIL: could not inspect normative test-prime target")
        failures += 1
    elif re.search(r"--lang he --profile he-dtt\b|--profile he-dtt --lang he\b", make_result.stdout):
        print("FAIL: normative test-prime target invokes the he-dtt profile")
        failures += 1
    else:
        print("PASS: expanded test-prime prerequisite recipes do not select he-dtt")
        passed += 1

    print(f"Prime/HE ownership gate: {passed} passed, {failures} failed")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
