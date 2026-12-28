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
SUITES = """assignment character_kinds clauses closed_calls counters determinism functions grammars
often_called often_called_changing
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


def prefixes(name):
    """Make sure both partial decisions run, as well as ordinary search."""
    outputs = []
    for mode in ("0", "auto", "eager"):
        done = subprocess.run([CETTA, "--lang", "prolog", "--profile", "swi", f"{name}.pl"],
                              cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                              env={**os.environ, "CETTA_PREPARED_PURE_NATIVE": mode,
                                   "CETTA_PREPARED_PURE_DEBUG": "1"})
        if done.returncode or "PASS:" not in done.stdout:
            return False, f"{name} {mode}: {done.stdout} {done.stderr[-400:]}"
        outputs.append(done.stdout)
        decisions = {line for line in done.stderr.splitlines() if line.startswith("prolog: ")}
        if mode == "0" and decisions:
            return False, f"{name}: compiled with native calls disabled"
        if mode == "eager":
            missing = {"prolog: report_digit/2 proved failure", "prolog: choose/2 resume last clause",
                       "prolog: outer/2 resume last clause",
                       "prolog: isolated/2 resume last clause"} - decisions
            if missing:
                return False, f"{name}: missing decisions {sorted(missing)}"
    return len(set(outputs)) == 1, f"{name}: {outputs[0].strip()} in all three modes"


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
jobs.append((prefixes, "guarded_prefixes"))
jobs += [(cleanups, programs) for programs in PROGRAMS]
results = list(ordered_cases(lambda job: job[0](job[1]), jobs, args.jobs))
for right, text in results:
    print("PASS" if right else "FAIL", text)
sys.exit(not all(right for right, _ in results))
