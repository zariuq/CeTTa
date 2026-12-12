#!/usr/bin/env python3
"""The PeTTa machine remembers how each builtin head takes equations (per
head and arity, under one key of program, library, session, symbol table and
`&self`).  Every PeTTa test program answers the same with the memo checking
each remembered decision against a fresh one (CETTA_PETTA_DISPATCH_MEMO=check,
which stops the program on a difference) as without the memo (=off).
Programs that end abnormally or answer differently from run to run without
the memo are only checked for differences in the decisions themselves.
With --key-changes, only the programs that change what a decision depends on:
those that give a registered builtin head equations, and those that import
after their first evaluation.

Usage: check_petta_dispatch_memo.py CETTA [--key-changes | PROGRAM ...]
"""
from petta_corpus_jobs import comparisons
import glob
import os
import re
import subprocess
import sys
import tempfile

# A program that writes a fixture file writes it here, not into the source
# tree, and apart from other runs of the same program.
FIXTURES = tempfile.TemporaryDirectory(prefix="petta-corpus-fixtures-")

TIMEOUT = 60
# Some fixtures are infinite searches meant for a bounded controller; a
# transition bound stops them where their own runners would.
TRANSITIONS = "2000000"


def run(cetta, program, memo, timeout):
    env = dict(os.environ, CETTA_PETTA_DISPATCH_MEMO=memo,
               CETTA_VALUE_FIXTURE_DIR=FIXTURES.name)
    env.setdefault("CETTA_PETTA_MACHINE_TRANSITION_LIMIT", TRANSITIONS)
    try:
        result = subprocess.run([cetta, "--lang", "petta", program],
                                capture_output=True, text=True, env=env,
                                timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    return result.returncode, result.stdout, result.stderr


def needs_absent_prolog_library(program):
    """Whether PROGRAM sets a flag through the optional Prolog library and
    this build lacks it: its hyperpose then has a worker per processor, not
    the one the flag asks for, and its answers vary from run to run.  The
    program's own gate skips it the same way."""
    if os.environ.get("CETTA_LIB_PROLOG_ENABLED", "1") == "1":
        return False
    with open(program) as handle:
        return "set_prolog_flag" in handle.read()


def compare(cetta, program):
    """None when the program answers alike; a reason to skip (the program
    ends abnormally or answers differently without the memo, run twice);
    or the failure."""
    if needs_absent_prolog_library(program):
        return program, "skipped: sets a flag through the optional Prolog library, absent here"
    off = run(cetta, program, "off", TIMEOUT)
    if off is None or off[0] < 0:
        # Still read what checking reports before the program ends.
        early = run(cetta, program, "check", 20)
        if early is not None and "petta dispatch memo:" in early[2]:
            return program, next(l for l in early[2].splitlines()
                                 if "petta dispatch memo:" in l)
        return program, "skipped: ends abnormally without the memo"
    # Checking recomputes every remembered decision, so it may run longer.
    checked = run(cetta, program, "check", 3 * TIMEOUT)
    if checked is not None and "petta dispatch memo:" in checked[2]:
        line = next(l for l in checked[2].splitlines()
                    if "petta dispatch memo:" in l)
        return program, line
    if checked is not None and checked[:2] == off[:2]:
        return program, None
    again = run(cetta, program, "off", TIMEOUT)
    if again is None or again[:2] != off[:2]:
        return program, "skipped: answers differently from run to run"
    if checked is None:
        return program, "times out with the memo checking"
    before, after = off[1].splitlines(), checked[1].splitlines()
    at = next((i for i, (a, b) in enumerate(zip(before, after)) if a != b),
              min(len(before), len(after)))
    shown = (before[at] if at < len(before) else "<end>",
             after[at] if at < len(after) else "<end>")
    return program, (f"answers differ: exit {off[0]} -> {checked[0]}, "
                     f"{len(before)} -> {len(after)} lines; "
                     f"line {at + 1}: {shown[0]!r} -> {shown[1]!r}")


def registered_builtins():
    """The heads the memo decides for: PeTTa's registered builtins."""
    source = open("src/petta_semantics.c").read()
    table = re.search(r"petta_registered_builtins\[\] = \{(.*?)\n\};", source, re.S)
    return set(re.findall(r'\{"([^"]+)", ', table.group(1))) if table else set()


def changes_key(path, builtins):
    """Gives a registered builtin head equations, or imports after it first
    evaluates something."""
    lines = [line.strip() for line in open(path, errors="replace")]
    heads = {head for line in lines
             for head in re.findall(r"\(= \(([^\s()]+)[\s)]", line)}
    first = next((i for i, line in enumerate(lines)
                  if line.startswith("!(") and not line.startswith("!(import!")), None)
    return bool(heads & builtins) or (first is not None and any(
        line.startswith("!(import!") for line in lines[first + 1:]))


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(2)
    cetta = os.path.abspath(sys.argv[1])
    if sys.argv[2:] == ["--key-changes"]:
        builtins = registered_builtins()
        programs = [p for p in sorted(glob.glob("tests/petta/*.metta"))
                    if changes_key(p, builtins)]
        if not builtins or not programs:
            print("FAIL: no PeTTa test program changes what a dispatch decision depends on")
            sys.exit(1)
    else:
        programs = sys.argv[2:] or sorted(glob.glob("tests/petta/*.metta"))
    failures, skipped = [], []
    for program, problem in comparisons(programs, lambda p: compare(cetta, p)):
        if problem is None:
            continue
        if problem.startswith("skipped"):
            skipped.append((program, problem))
        else:
            failures.append((program, problem))
    for program, problem in failures:
        print(f"FAIL: {program}: {problem}")
    if failures:
        sys.exit(1)
    print(f"PASS: {len(programs) - len(skipped)} PeTTa programs answer the same "
          f"with every remembered dispatch decision checked as without the memo"
          + (f" ({len(skipped)} skipped: they end abnormally or vary without it)"
             if skipped else ""))
    for program, reason in skipped:
        print(f"  {program}: {reason[len('skipped: '):]}")


if __name__ == "__main__":
    main()
