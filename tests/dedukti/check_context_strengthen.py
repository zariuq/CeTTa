#!/usr/bin/env python3
"""Check Dedukti shared MAM context-strengthening scaling and adversarial controls.

usage: check_context_strengthen.py PROGRAM [--sizes N1,N2] [--measure]

Exercises open subterms (referencing an outer parameter x) reused across many
nested unused inner binders (including depths > 31 crossing the 32-bit loose-
index slot boundary), plus negative controls for open-result shadowing,
dependent return-type transport, unannotated lambda completion under unused
binders, and mismatched outer-variable types."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile


def open_chain(var: str, depth: int) -> str:
    t = var
    for _ in range(depth):
        t = f"(f {t})"
    return t


def build_scaling_theory(binders: int, chain_depth: int, decls: int = 8) -> str:
    """Build a Dedukti theory where each declaration reuses an open subterm E(x)
    under 1..`binders` distinct unused inner binders."""
    lines = [
        "T : Type.",
        "U : Type.",
        "u0 : U.",
        "f : T -> T.",
        "P : T -> Type.",
        "combine : T -> T -> T.",
        "step : T -> (U -> T) -> T.",
        "mkP : x : T -> P x.",
        "useP : x : T -> P x -> (U -> T) -> T.",
    ]
    e_x = open_chain("x", chain_depth)
    # Build nested lambdas y_0 .. y_{binders-1} : U, reusing the exact same open term
    # `e_x` and `mkP e_x` at EVERY binder depth d = 1..binders.
    for d_idx in range(decls):
        body = f"combine {e_x} {e_x}"
        for b in range(binders - 1, -1, -1):
            # Alternate ordinary open term and dependent-type call `useP e_x (mkP e_x)`.
            if b % 2 == 0:
                body = f"step {e_x} (y{b} : U => {body})"
            else:
                body = f"useP {e_x} (mkP {e_x}) (y{b} : U => {body})"
        lines.append(f"thm s{d_idx} : T -> T := x : T => {body}.")
    return "\n".join(lines) + "\n"


def build_controls():
    """Return list of (name, theory_text, expect_accept) positive and negative controls."""
    base = "\n".join([
        "T : Type.",
        "U : Type.",
        "f : T -> T.",
        "P : T -> Type.",
        "Dep : x : T -> P x -> Type.",
        "mkDep : x : T -> h : P x -> Dep x h.",
        "ho : (T -> T) -> T.",
        "useT : T -> T.",
        "def IdT : T -> T.",
        "[x] IdT x --> x.",
    ]) + "\n"
    controls = []

    # 1. Positive: dependent open return type transported across unused inner binder.
    controls.append((
        "pos_dependent_return_transport",
        base + "thm ok_dep : x : T -> h : P x -> U -> Dep x h := x : T => h : P x => y : U => mkDep x h.\n",
        True,
    ))

    # 2. Negative: open expected type depends on inner binder y (must NOT conflate y with x).
    controls.append((
        "neg_expected_depends_on_inner_binder",
        base + "thm bad_inner_exp : x : T -> y : T -> P y := x : T => y : T => (w : P x => w) (mkP_missing).\n",
        False,
    ))
    controls.append((
        "neg_open_result_shadowing",
        base + "mkP : x : T -> P x.\n"
        + "thm bad_shadow : x : T -> y : T -> P y := x : T => y : T => mkP (f x).\n",
        False,
    ))

    # 3. Positive: unannotated lambda completion inside open call under unused binders.
    controls.append((
        "pos_unannotated_lambda_under_unused",
        base + "thm ok_unannot : x : T -> U -> U -> T := x : T => y0 : U => y1 : U => ho (z => f x).\n",
        True,
    ))

    # 4. Negative: unannotated lambda returns inner binder of wrong type U instead of T.
    controls.append((
        "neg_unannotated_lambda_wrong_inner",
        base + "thm bad_unannot : x : T -> U -> U -> T := x : T => y0 : U => y1 : U => ho (z => y0).\n",
        False,
    ))

    # 5. Negative: outer variable x has type U, inner unused binder y has type T; useT x must fail.
    controls.append((
        "neg_outer_type_mismatch_despite_inner_T",
        base + "thm bad_outer : x : U -> y : T -> T := x : U => y : T => useT x.\n",
        False,
    ))

    # 6. Positive: deep peeling > 31 unused binders (40 binders crossing 32-bit slot boundary).
    lam40 = " => ".join([f"y{i} : U" for i in range(40)])
    ty40 = " -> ".join(["U"] * 40 + ["T"])
    e16 = open_chain("x", 16)
    controls.append((
        "pos_deep_peel_40_binders",
        base + f"combine : T -> T -> T.\nthm ok_40 : x : T -> {ty40} := x : T => {lam40} => combine {e16} {e16}.\n",
        True,
    ))

    # 7. Negative: deep peeling > 31 binders where inner binder y35 (wrong type U) is returned instead of x.
    controls.append((
        "neg_deep_peel_40_wrong_inner",
        base + f"thm bad_40 : x : T -> {ty40} := x : T => {lam40} => y35.\n",
        False,
    ))

    return controls


def run_dk(program: str, text: str, measure: bool = False):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "strengthen.dk"
        path.write_text(text)
        cmd = [program, "--lang", "dedukti", str(path)]
        if measure:
            cmd = ["perf", "stat", "-x,", "-e", "instructions:u,cycles:u", "--", *cmd]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        return proc


def parse_perf(stderr: str):
    inst = cyc = None
    for line in stderr.splitlines():
        parts = line.split(",")
        if len(parts) >= 3 and parts[0].isdigit():
            if "instructions" in parts[2]:
                inst = int(parts[0])
            elif "cycles" in parts[2]:
                cyc = int(parts[0])
    return inst, cyc


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("program")
    ap.add_argument("--sizes", default="24,48")
    ap.add_argument("--chain", type=int, default=64)
    ap.add_argument("--decls", type=int, default=8)
    ap.add_argument("--measure", action="store_true")
    args = ap.parse_args()

    sizes = [int(s) for s in args.sizes.split(",")]
    for b in sizes:
        th = build_scaling_theory(b, args.chain, args.decls)
        proc = run_dk(args.program, th, measure=args.measure)
        if proc.returncode != 0 or "(dk:accepted" not in proc.stdout:
            print(f"FAIL scaling binders={b}: rc={proc.returncode} out={proc.stdout!r} err={proc.stderr!r}", file=sys.stderr)
            return 1
        if args.measure:
            inst, cyc = parse_perf(proc.stderr)
            print(f"binders={b} chain={args.chain} decls={args.decls}: inst={inst} cyc={cyc}")
        else:
            print(f"PASS scaling binders={b} chain={args.chain} decls={args.decls}")

    for name, text, expect_accept in build_controls():
        proc = run_dk(args.program, text, measure=False)
        accepted = proc.returncode == 0 and "(dk:accepted" in proc.stdout
        if accepted != expect_accept:
            print(f"FAIL control {name}: expected accept={expect_accept}, got rc={proc.returncode} out={proc.stdout!r}", file=sys.stderr)
            return 1
    print(f"PASS: all {len(build_controls())} context-strengthening positive & negative controls")
    return 0


if __name__ == "__main__":
    sys.exit(main())
