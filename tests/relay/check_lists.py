#!/usr/bin/env python3
"""Check full results and the instruction target for benchmarks/relay/lists.metta.

All kernels and input construction run in the same source file in both
languages. This oracle supplies command-line parameters and checks the
returned data. The optional target includes startup and printing.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import statistics
import subprocess
import time


ROOT = Path(__file__).resolve().parents[2]
NONTRIVIAL_SAMPLE = (3, 1, 4, 1, 5, 9, 2, 6)


def check(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def constructed_sequence(size: int) -> list[int]:
    """Independent Python oracle for `(build-* size)` using `item(i) = (37*i + 13) % 97`."""
    return [(i * 37 + 13) % 97 for i in range(1, size + 1)]


def repeated_sequence(size: int, value: int = 7) -> list[int]:
    return [value] * size


def fmt_expr_list(values: list[int]) -> str:
    return "(" + " ".join(str(v) for v in values) + ")"


def fmt_cons_list(values: list[int]) -> str:
    out = "Nil"
    for v in reversed(values):
        out = f"(Cons {v} {out})"
    return out


def oracle_expected(kernel: str, values: list[int]) -> str:
    if kernel in ("expr-sum", "cons-sum", "ho-sum"):
        return str(sum(values))
    if kernel == "expr-reverse":
        return fmt_expr_list(list(reversed(values)))
    if kernel == "cons-reverse":
        return fmt_cons_list(list(reversed(values)))
    if kernel in ("expr-map", "ho-map"):
        return fmt_expr_list([2 * x + 1 for x in values])
    if kernel == "cons-map":
        return fmt_cons_list([2 * x + 1 for x in values])
    raise ValueError(f"unknown kernel: {kernel}")


PROGRAM = ROOT / "benchmarks/relay/lists.metta"
KERNELS = ("expr-sum", "expr-reverse", "expr-map", "cons-sum", "cons-reverse",
           "cons-map", "ho-sum", "ho-map")


def expected_values(mode: str, size: int) -> list[int]:
    if mode == "sample":
        return list(NONTRIVIAL_SAMPLE)
    if mode == "repeated":
        return repeated_sequence(size)
    if mode == "nontrivial":
        return constructed_sequence(size)
    raise ValueError(mode)


def normalize_output(lang: str, stdout: str) -> str:
    lines = stdout.splitlines()
    if lang == "petta":
        check(lines[:2] == ["true", "true"], f"PeTTa imports failed: {lines[:2]}")
        lines = lines[2:]
    check(len(lines) == 1, f"{lang}: expected 1 output line, got {len(lines)}: {stdout[:200]!r}")
    line = lines[0]
    if lang == "relay":
        check(line.startswith("[") and line.endswith("]"),
              f"relay: expected [value] row, got {line[:200]!r}")
        return line[1:-1]
    return line


def run_once(
    binary: Path,
    lang: str,
    arguments: tuple[str, str, str],
    expected: str,
    *,
    measure: bool,
    timeout: int = 120,
) -> tuple[int, int, float]:
    cmd = [str(binary), "--quiet", "--lang", lang, str(PROGRAM), *arguments]
    if measure:
        cmd = [
            "perf", "stat", "-x,", "-e", "instructions:u", "--",
            "/usr/bin/time", "-f", "peak=%M", *cmd,
        ]
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    elapsed = time.perf_counter() - t0
    check(
        proc.returncode == 0,
        f"{lang} {arguments} exited {proc.returncode}: stderr={proc.stderr[:300]!r}",
    )
    actual = normalize_output(lang, proc.stdout)
    check(
        actual == f"(Value {expected})",
        f"{lang} {arguments} oracle mismatch:\n"
        f"  got:  {actual[:180]!r}\n  want: {expected[:180]!r}",
    )
    if not measure:
        check(not proc.stderr, f"{lang} {arguments} unexpected stderr: {proc.stderr[:200]!r}")
        return 0, 0, elapsed
    ins_vals = [int(line.split(",")[0]) for line in proc.stderr.splitlines() if ",instructions:u," in line]
    rss_vals = [int(line[5:]) for line in proc.stderr.splitlines() if line.startswith("peak=")]
    check(len(ins_vals) == 1 and len(rss_vals) == 1,
          f"{lang}: failed to parse perf/time stderr: {proc.stderr[:300]!r}")
    return ins_vals[0], rss_vals[0], elapsed


def verify_oracle_sanity() -> None:
    """Confirm the independent oracle distinguishes order, duplicates, and transformations."""
    sample = list(NONTRIVIAL_SAMPLE)
    check(oracle_expected("expr-reverse", sample) != fmt_expr_list(sample),
          "asymmetric sample must change under reverse")
    check(oracle_expected("cons-reverse", sample) != fmt_cons_list(sample),
          "asymmetric Cons/Nil sample must change under reverse")
    check(oracle_expected("expr-reverse", repeated_sequence(5, 7)) == "(7 7 7 7 7)",
          "repeated reverse must preserve multiplicity")
    check(oracle_expected("expr-sum", repeated_sequence(5, 7)) == "35",
          "repeated sum must preserve duplicates")
    check(oracle_expected("expr-map", []) == "()" and oracle_expected("cons-map", []) == "Nil",
          "empty map oracle failed")


def verify_correctness_cases(binary: Path, selected: list[str]) -> int:
    """Verify exact Relay == PeTTa == Python oracle agreement on empty, repeated, and nontrivial inputs."""
    cases = (
        ("nontrivial", 0),
        ("repeated", 1),
        ("repeated", 7),
        ("sample", len(NONTRIVIAL_SAMPLE)),
        ("nontrivial", 16),
    )
    checked = 0
    for kernel in selected:
        for mode, size in cases:
            expected = oracle_expected(kernel, expected_values(mode, size))
            arguments = kernel, str(size), mode
            for lang in ("petta", "relay"):
                run_once(binary, lang, arguments, expected, measure=False)
                checked += 1
    return checked


def check_instruction_target(
    binary: Path,
    selected: list[str],
    sizes: list[int],
    repeats: int,
    target_ratio: float,
    assert_target: bool,
) -> None:
    print(
        f"{'kernel':14s} {'input':14s} {'petta_M':>9s} {'relay_M':>9s} {'ins_x':>7s} "
        f"{'petta_ms':>9s} {'relay_ms':>9s} {'ms_x':>7s} {'pRSS_MiB':>9s} {'rRSS_MiB':>9s} {'goal':>6s}"
    )
    over_target: list[tuple[str, str, float]] = []
    # Include one repeated-at-scale workload alongside nontrivial scaled sizes.
    workload_specs: list[tuple[str, int]] = [("repeated", 100)] + [("nontrivial", n) for n in sizes]
    for kernel in selected:
        for mode, size in workload_specs:
            expected = oracle_expected(kernel, expected_values(mode, size))
            arguments = kernel, str(size), mode
            samples: dict[str, list[tuple[int, int, float]]] = {"petta": [], "relay": []}
            # Warm up once per language (also validates correctness before timing).
            for lang in ("petta", "relay"):
                run_once(binary, lang, arguments, expected, measure=False)
            for trial in range(repeats):
                order = ("petta", "relay") if trial % 2 == 0 else ("relay", "petta")
                for lang in order:
                    samples[lang].append(run_once(binary, lang, arguments, expected, measure=True))
            p_ins = statistics.median(s[0] for s in samples["petta"])
            r_ins = statistics.median(s[0] for s in samples["relay"])
            p_rss = statistics.median(s[1] for s in samples["petta"]) / 1024.0
            r_rss = statistics.median(s[1] for s in samples["relay"]) / 1024.0
            p_ms = statistics.median(s[2] for s in samples["petta"]) * 1000.0
            r_ms = statistics.median(s[2] for s in samples["relay"]) * 1000.0
            ins_ratio = r_ins / p_ins if p_ins > 0 else float("inf")
            ms_ratio = r_ms / p_ms if p_ms > 0 else float("inf")
            label = f"{mode}:{size}"
            ok = ins_ratio <= target_ratio
            if not ok:
                over_target.append((kernel, label, ins_ratio))
            print(
                f"{kernel:14s} {label:14s} {p_ins/1e6:9.2f} {r_ins/1e6:9.2f} {ins_ratio:6.2f}x "
                f"{p_ms:9.2f} {r_ms:9.2f} {ms_ratio:6.2f}x {p_rss:9.1f} {r_rss:9.1f} "
                f"{'OK' if ok else 'OVER':>6s}",
                flush=True,
            )
    if assert_target and over_target:
        detail = ", ".join(f"{k}({l})={r:.2f}x" for k, l, r in over_target)
        raise SystemExit(f"FAIL: exceeded <= {target_ratio:.2f}x target: {detail}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--sizes", type=int, nargs="+", default=[100, 500, 2000])
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--kernels", nargs="+", default=list(KERNELS))
    parser.add_argument("--target", type=float, default=3.0)
    parser.add_argument("--assert-target", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    opts = parser.parse_args()

    check(opts.repeat >= 1, "--repeat must be >= 1")
    check(all(n >= 0 for n in opts.sizes), "--sizes must be non-negative")
    unknown = [k for k in opts.kernels if k not in KERNELS]
    check(not unknown, f"unknown kernels: {unknown}")

    binary = opts.binary.resolve(strict=True)
    verify_oracle_sanity()
    checked = verify_correctness_cases(binary, opts.kernels)
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()[:16]
    print(f"binary={binary.name} sha256={digest} correctness_checks={checked} (empty/repeated/nontrivial PASS)",
          flush=True)
    if not opts.check_only:
        check_instruction_target(binary, opts.kernels, opts.sizes, opts.repeat, opts.target, opts.assert_target)


if __name__ == "__main__":
    main()
