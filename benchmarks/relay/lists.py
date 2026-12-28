#!/usr/bin/env python3
"""Compare identical ordinary sum/reverse/map list programs in Relay and PeTTa.

Every workload runs the exact same MeTTa source file under `--lang petta` and
`--lang relay`, including list construction cost, process startup, evaluation,
and full value output. Every returned value is checked element-for-element
against an independent Python oracle across empty, repeated, and nontrivial
inputs before and during measurement.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import statistics
import subprocess
import tempfile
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


def list_builder_source(kind: str, input_mode: str, size: int) -> tuple[str, str, list[int]]:
    """Return (helper_defs, list_expr, oracle_values) keeping construction in-program."""
    if input_mode == "empty":
        if kind == "expr":
            return "", "()", []
        return "", "Nil", []
    if input_mode == "repeated":
        values = repeated_sequence(size, 7)
        if kind == "expr":
            defs = (
                "(= (build-rep $n $acc)\n"
                "   (if (<= $n 0) $acc (build-rep (- $n 1) (cons-atom 7 $acc))))\n"
            )
            return defs, f"(build-rep {size} ())", values
        defs = (
            "(= (build-rep $n $acc)\n"
            "   (if (<= $n 0) $acc (build-rep (- $n 1) (Cons 7 $acc))))\n"
        )
        return defs, f"(build-rep {size} Nil)", values
    if input_mode == "sample":
        values = list(NONTRIVIAL_SAMPLE)
        if kind == "expr":
            expr = "()"
            for v in reversed(values):
                expr = f"(cons-atom {v} {expr})"
            return "", expr, values
        return "", fmt_cons_list(values), values
    if input_mode == "nontrivial":
        values = constructed_sequence(size)
        item_def = "(= (item $i) (% (+ (* $i 37) 13) 97))\n"
        if kind == "expr":
            defs = (
                item_def
                + "(= (build-list $n $acc)\n"
                "   (if (<= $n 0) $acc (build-list (- $n 1) (cons-atom (item $n) $acc))))\n"
            )
            return defs, f"(build-list {size} ())", values
        defs = (
            item_def
            + "(= (build-list $n $acc)\n"
            "   (if (<= $n 0) $acc (build-list (- $n 1) (Cons (item $n) $acc))))\n"
        )
        return defs, f"(build-list {size} Nil)", values
    raise ValueError(f"unknown input_mode: {input_mode}")


KERNELS: tuple[tuple[str, str, str], ...] = (
    (
        "expr-sum",
        "expr",
        "(= (list-sum $xs) (foldl-atom $xs 0 $acc $x (+ $acc $x)))\n"
        "!(list-sum {LIST})\n",
    ),
    (
        "expr-reverse",
        "expr",
        "(= (list-rev $xs) (foldl-atom $xs () $acc $x (cons-atom $x $acc)))\n"
        "!(list-rev {LIST})\n",
    ),
    (
        "expr-map",
        "expr",
        "(= (list-map $xs) (map-atom $xs $x (+ (* $x 2) 1)))\n"
        "!(list-map {LIST})\n",
    ),
    (
        "cons-sum",
        "cons",
        "(= (cons-sum Nil $acc) $acc)\n"
        "(= (cons-sum (Cons $h $t) $acc) (cons-sum $t (+ $acc $h)))\n"
        "!(cons-sum {LIST} 0)\n",
    ),
    (
        "cons-reverse",
        "cons",
        "(= (cons-rev Nil $acc) $acc)\n"
        "(= (cons-rev (Cons $h $t) $acc) (cons-rev $t (Cons $h $acc)))\n"
        "!(cons-rev {LIST} Nil)\n",
    ),
    (
        "cons-map",
        "cons",
        "(= (cons-map Nil) Nil)\n"
        "(= (cons-map (Cons $h $t)) (Cons (+ (* $h 2) 1) (cons-map $t)))\n"
        "!(cons-map {LIST})\n",
    ),
    (
        "ho-sum",
        "expr",
        "(= (ho-fold $f $z $xs) (foldl-atom $xs $z $acc $x ($f $acc $x)))\n"
        "(= (ho-sum $xs) (ho-fold + 0 $xs))\n"
        "!(ho-sum {LIST})\n",
    ),
    (
        "ho-map",
        "expr",
        "(= (step $x) (+ (* $x 2) 1))\n"
        "(= (ho-map $f $xs) (map-atom $xs $x ($f $x)))\n"
        "!(ho-map step {LIST})\n",
    ),
)

KERNEL_MAP = {name: (kind, body) for name, kind, body in KERNELS}


def build_program(kernel: str, input_mode: str, size: int) -> tuple[str, str]:
    kind, body = KERNEL_MAP[kernel]
    defs, list_expr, values = list_builder_source(kind, input_mode, size)
    source = defs + body.format(LIST=list_expr)
    expected = oracle_expected(kernel, values)
    return source, expected


def normalize_output(lang: str, stdout: str) -> str:
    lines = stdout.splitlines()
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
    program_path: Path,
    expected: str,
    *,
    measure: bool,
    timeout: int = 120,
) -> tuple[int, int, float]:
    cmd = [str(binary), "--lang", lang, str(program_path)]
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
        f"{lang} {program_path.name} exited {proc.returncode}: stderr={proc.stderr[:300]!r}",
    )
    actual = normalize_output(lang, proc.stdout)
    check(
        actual == expected,
        f"{lang} {program_path.name} oracle mismatch:\n"
        f"  got:  {actual[:180]!r}\n  want: {expected[:180]!r}",
    )
    if not measure:
        check(not proc.stderr, f"{lang} {program_path.name} unexpected stderr: {proc.stderr[:200]!r}")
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
        ("empty", 0),
        ("repeated", 1),
        ("repeated", 7),
        ("sample", len(NONTRIVIAL_SAMPLE)),
        ("nontrivial", 16),
    )
    checked = 0
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for kernel in selected:
            for mode, size in cases:
                source, expected = build_program(kernel, mode, size)
                prog = td_path / f"{kernel}_{mode}_{size}.metta"
                prog.write_text(source)
                for lang in ("petta", "relay"):
                    run_once(binary, lang, prog, expected, measure=False)
                    checked += 1
    return checked


def benchmark_sizes(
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
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for kernel in selected:
            for mode, size in workload_specs:
                source, expected = build_program(kernel, mode, size)
                prog = td_path / f"{kernel}_{mode}_{size}.metta"
                prog.write_text(source)
                samples: dict[str, list[tuple[int, int, float]]] = {"petta": [], "relay": []}
                # Warm up once per language (also validates correctness before timing).
                for lang in ("petta", "relay"):
                    run_once(binary, lang, prog, expected, measure=False)
                for trial in range(repeats):
                    order = ("petta", "relay") if trial % 2 == 0 else ("relay", "petta")
                    for lang in order:
                        samples[lang].append(run_once(binary, lang, prog, expected, measure=True))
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
    parser.add_argument("--kernels", nargs="+", default=[name for name, _, _ in KERNELS])
    parser.add_argument("--target", type=float, default=3.0)
    parser.add_argument("--assert-target", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    opts = parser.parse_args()

    check(opts.repeat >= 1, "--repeat must be >= 1")
    check(all(n >= 0 for n in opts.sizes), "--sizes must be non-negative")
    unknown = [k for k in opts.kernels if k not in KERNEL_MAP]
    check(not unknown, f"unknown kernels: {unknown}")

    binary = opts.binary.resolve(strict=True)
    verify_oracle_sanity()
    checked = verify_correctness_cases(binary, opts.kernels)
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()[:16]
    print(f"binary={binary.name} sha256={digest} correctness_checks={checked} (empty/repeated/nontrivial PASS)",
          flush=True)
    if not opts.check_only:
        benchmark_sizes(binary, opts.kernels, opts.sizes, opts.repeat, opts.target, opts.assert_target)


if __name__ == "__main__":
    main()
