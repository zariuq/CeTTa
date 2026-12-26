"""Calls that run as compiled functions give what the search gives.

Suites about calls run with every call compiled at once. For programs made by chance, what a cleanup
sees is compared with and without compiled calls.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from case_workers import add_jobs, ordered_cases

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cetta", type=Path)
add_jobs(parser)
args = parser.parse_args()
CETTA = args.cetta.resolve()
SUITES = """assignment clauses counters determinism functions often_called often_called_changing
random_clauses random_functions woken""".split()
PROGRAMS = [("random_cleanups", "1", "80"), ("random_cleanups", "185", "225"), ("random_cleanups", "250", "270"),
            ("random_cleanups", "100121", "100200"),
            ("random_cleanups_changing", "1", "80"), ("random_cleanups_changing", "185", "270")]


def run(mode, *args):
    done = subprocess.run([CETTA, "--lang", "prolog", "--profile", "swi", *args], cwd=ROOT,
                          env={**os.environ, "CETTA_PREPARED_PURE_NATIVE": mode},
                          stdin=subprocess.DEVNULL, capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def suite(name):
    code, text = run("eager", f"{name}.pl")
    right = code == 0 and "FAIL" not in text
    return right, f"{name}: {text.strip().splitlines()[-1] if text.strip() else 'no output'}"


def cleanups(programs):
    name, *numbers = programs
    code, search = run("0", f"{name}.pl", "--", *numbers)
    other, compiled = run("eager", f"{name}.pl", "--", *numbers)
    lines = [pair for pair in zip(search.splitlines(), compiled.splitlines()) if pair[0] != pair[1]]
    right = code == other == 0 and search == compiled and "[c]" in search
    shown = "".join(f"\n  search   {a}\n  compiled {b}" for a, b in lines[:3])
    return right, f"{name} {'-'.join(numbers)}: {len(search.splitlines())} goals{shown}"


jobs = [(suite, name) for name in SUITES if (ROOT / f"{name}.pl").exists()]
assert len(jobs) == len(SUITES), "a suite is missing"
jobs += [(cleanups, programs) for programs in PROGRAMS]
results = list(ordered_cases(lambda job: job[0](job[1]), jobs, args.jobs))
for right, text in results:
    print("PASS" if right else "FAIL", text)
sys.exit(not all(right for right, _ in results))
