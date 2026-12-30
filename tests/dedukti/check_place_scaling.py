#!/usr/bin/env python3
"""Check Dedukti dependent-application and binder-place scaling and controls.

usage: check_place_scaling.py PROGRAM [--sizes N1,N2] [--measure]

Generates dependent-telescope Dedukti theories in two sizes where each
declaration applies a polymorphic/dependent operator under nested binders to
distinct arguments whose types are deep expressions mentioning earlier
arguments. Verifies positive and negative controls (mismatched dependent
argument, shifted binder mismatch, unannotated lambda domain completion, and
convertible-only annotated lambda domain). With --measure, prints perf
instruction counts for both sizes."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def chain(var: str, depth: int) -> str:
    t = var
    for _ in range(depth):
        t = f"(f {t})"
    return t


def build_theory(size: int, chain_depth: int = 32, binders: int = 6,
                 bad_arg: bool = False, bad_var: bool = False) -> str:
    """Build a Dedukti theory with `size` distinct dependent calls, each
    checking a `size`-argument dependent telescope with distinct dependent
    domains under nested binders."""
    lines = [
        "T : Type.",
        "f : T -> T.",
        "P : T -> Type.",
        "B : Type.",
        "b0 : B.",
    ]
    # Dependent operator with distinct dependent domains:
    # op : x : T -> h0 : P (f^{d} x) -> h1 : P (f^{d+1} x) -> ... -> h_{k-1} : P (f^{d+k-1} x) -> P (f^{d+k} x).
    k = max(4, size)
    doms_x = [f"P {chain('x', chain_depth + j)}" for j in range(k)]
    ret_x = f"P {chain('x', chain_depth + k)}"
    op_args = " -> ".join(["x : T"] + [f"h{j} : {doms_x[j]}" for j in range(k)] + [ret_x])
    lines.append(f"op : {op_args}.")
    # Higher-order dependent operator: checks nested lambdas against a delayed Pi spine
    # whose domains depend on x AND on surrounding binders.
    hop_lam_ty = " -> ".join(
        [f"u{j} : B" for j in range(binders)]
        + [f"w{j} : {doms_x[j]}" for j in range(k)]
        + [ret_x]
    )
    lines.append(f"hop : x : T -> ({hop_lam_ty}) -> {ret_x}.")
    for i in range(size):
        lines.append(f"a{i} : T.")
        doms_a = [f"P {chain(f'a{i}', chain_depth + j)}" for j in range(k)]
        ret_a = f"P {chain(f'a{i}', chain_depth + k)}"
        if bad_arg and i == size - 1:
            lines.append("a_wrong : T.")
            lines.append(f"p_wrong : P {chain('a_wrong', chain_depth + k - 1)}.")
        arg_list = " ".join([f"w{j}" for j in range(k)])
        if bad_arg and i == size - 1:
            arg_list = " ".join([f"w{j}" for j in range(k - 1)] + ["p_wrong"])
        target_a = f"a{i}"
        body = f"op {target_a} {arg_list}"
        if bad_var and i == size - 1:
            body = "u0"
        thm_lam = " => ".join(
            [f"u{j} : B" for j in range(binders)]
            + [f"w{j} : {doms_a[j]}" for j in range(k)]
        )
        lines.append(f"thm t{i} : {ret_a} := hop {target_a} ({thm_lam} => {body}).")
    # Unannotated lambda completion + convertible-only annotated lambda domain.
    lines.extend([
        "def IdT : T -> T.",
        "[x] IdT x --> x.",
        "thm unannot : x : T -> P (f x) -> P (f x) := x => p => p.",
        "thm conv_dom : P (IdT a0) -> P a0 := w : P a0 => w.",
    ])
    return "\n".join(lines) + "\n"


def run_dk(program: str, text: str, measure: bool = False):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "place_scaling.dk"
        path.write_text(text)
        cmd = [program, "--lang", "dedukti", str(path)]
        if measure:
            cmd = ["perf", "stat", "-x,", "-e", "instructions:u,cycles:u", "--", *cmd]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        insns = cycles = None
        if measure:
            for line in proc.stderr.splitlines():
                parts = line.split(",")
                if len(parts) >= 3:
                    if "instructions:u" in parts[2]:
                        insns = int(parts[0])
                    elif "cycles:u" in parts[2]:
                        cycles = int(parts[0])
        return proc.returncode, proc.stdout, proc.stderr, insns, cycles


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("program")
    ap.add_argument("--sizes", default="12,24")
    ap.add_argument("--depth", type=int, default=32)
    ap.add_argument("--measure", action="store_true")
    args = ap.parse_args()
    program = str(Path(args.program).resolve())
    sizes = [int(s) for s in args.sizes.split(",")]

    for n in sizes:
        rc, out, err, insns, cycles = run_dk(
            program, build_theory(n, chain_depth=args.depth), measure=args.measure
        )
        if rc != 0:
            print(f"FAIL: positive size={n} exited {rc}\n{out}\n{err}", file=sys.stderr)
            return 1
        if args.measure:
            print(f"PASS: dedukti size={n} depth={args.depth} instructions={insns:,} cycles={cycles:,}")
        else:
            print(f"PASS: dedukti size={n} depth={args.depth}")

    # Negative controls: mismatched dependent argument, wrong binder index,
    # and unannotated lambda with ill-typed body must all be refused (rc == 1).
    neg_cases = [
        ("mismatched dependent argument", build_theory(6, chain_depth=12, bad_arg=True)),
        ("wrong binder variable under lambdas", build_theory(6, chain_depth=12, bad_var=True)),
        ("unannotated lambda ill-typed body",
         "T : Type. B : Type. b0 : B. P : T -> Type.\n"
         "thm bad : x : T -> P x -> P x := x => p => b0.\n"),
        ("annotated lambda wrong domain",
         "T : Type. B : Type.\n"
         "thm bad : T -> T := x : B => x.\n"),
    ]
    for label, text in neg_cases:
        rc, out, err, _, _ = run_dk(program, text, measure=False)
        if rc != 1:
            print(f"FAIL: negative '{label}' exited {rc} (expected 1)\n{out}\n{err}", file=sys.stderr)
            return 1
        print(f"PASS: negative '{label}' refused")
    return 0


if __name__ == "__main__":
    sys.exit(main())
