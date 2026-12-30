#!/usr/bin/env python3
"""Check HE eval/evalc under =e/=% and compound =e e-matching in PeTTa and HE."""
from pathlib import Path
import subprocess
import sys


def run_cetta(binary, flags, program):
    proc = subprocess.run(
        [binary, *flags, "-e", program],
        capture_output=True,
        text=True,
        timeout=30,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"cetta {' '.join(flags)} exited {proc.returncode}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return [line.strip() for line in proc.stdout.splitlines() if line.strip()]


def expect(name, got, expected):
    if got != expected:
        raise AssertionError(f"{name}:\n  got:      {got}\n  expected: {expected}")


def main(binary):
    # 1. HE eval and evalc observe =e and =% identically to direct calls and metta.
    he_eq = """
    (= (plus Z $y) $y)
    (=e sum plus)
    !(sum Z a)
    !(eval (sum Z a))
    !(evalc (sum Z a) &self)
    !(metta (sum Z a) %Undefined% &self)
    """
    expect(
        "he-eval-evalc-eq-alias",
        run_cetta(binary, ["--lang", "he", "--profile", "extended"], he_eq),
        ["[a]", "[a]", "[a]", "[a]"],
    )

    he_dir = """
    (=% (plus Z $y) $y)
    !(plus Z a)
    !(eval (plus Z a))
    !(evalc (plus Z a) &self)
    !(metta (plus Z a) %Undefined% &self)
    """
    expect(
        "he-eval-evalc-directional",
        run_cetta(binary, ["--lang", "he", "--profile", "extended"], he_dir),
        ["[a]", "[a]", "[a]", "[a]"],
    )

    # Default profile does not admit =e or =%.
    expect(
        "he-default-unadmitted",
        run_cetta(binary, ["--lang", "he"], he_eq),
        ["[(sum Z a)]", "[(sum Z a)]", "[(sum Z a)]", "[(sum Z a)]"],
    )

    # 2. Compound =e e-matching in calls and eq:match across PeTTa and HE:
    #    - Peano (=e one (S Z)), nested (=e two (S one)), grounded (=e 1 (S Z))
    #    - Multi-member backtracking on repeated variables
    #    - Cyclic (=e> loop (f loop)) termination
    #    - Live removal invalidation
    compound_prog = """
    (= (plus Z $y) $y)
    (= (plus (S $x) $y) (S (plus $x $y)))
    (=e one (S Z))
    (=e two (S one))
    (=e 1 (S Z))
    !(plus one Z)
    !(plus two one)
    !(plus 1 Z)
    !(collapse (eq:match &self (plus (S $x) $y) ($x $y)))
    (plus one Z)
    !(collapse (eq:match &self (plus (S $x) $y) ($x $y)))
    (=e c (S a))
    (=e c (S b))
    (= (same-tag (S $x) $x) (hit $x))
    !(same-tag c b)
    !(same-tag c a)
    (=e> loop (f loop))
    (= (unwrap (f (f $x))) (got $x))
    !(unwrap loop)
    !(let $_ (remove-atom &self (=e one (S Z))) (collapse (plus one Z)))
    """
    expect(
        "petta-compound-ematch",
        run_cetta(binary, ["--lang", "petta", "--profile", "extended"], compound_prog),
        [
            "(S Z)",
            "(S (S one))",
            "(S Z)",
            "()",
            "((Z Z))",
            "(hit b)",
            "(hit a)",
            "(got loop)",
            "()",
        ],
    )
    expect(
        "he-compound-ematch",
        run_cetta(binary, ["--lang", "he", "--profile", "extended"], compound_prog),
        [
            "[(S Z)]",
            "[(S (S one))]",
            "[(S Z)]",
            "[()]",
            "[((Z Z))]",
            "[(hit b)]",
            "[(hit a)]",
            "[(got loop)]",
            "[((plus one Z))]",
        ],
    )
    print("PASS: HE eval/evalc under =e/=% and compound =e e-matching in PeTTa and HE")


if __name__ == "__main__":
    main(str(Path(sys.argv[1]).resolve()))
