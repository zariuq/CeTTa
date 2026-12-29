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
SUITES = """assignment character_kinds choice_entry clauses closed_calls counters determinism functions grammars limits
often_called often_called_changing
random_clauses random_functions retained_lists woken""".split()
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
    """Check that the intended compiled decisions run, as well as ordinary search."""
    expected = {
        "guarded_results": {"prolog: ends/2 compiled", "prolog: none/2 proved failure"},
        "guarded_prefixes": {"prolog: report_digit/2 proved failure", "prolog: choose/2 resume last clause",
                             "prolog: outer/2 resume last clause", "prolog: isolated/2 resume last clause"},
        "private_prefixes": {"prolog: stream/2 delivered private prefix",
                             "prolog: stream/2 discarded private prefix"},
        "private_equations": {"prolog: pair_fields/2 private equations",
                              "prolog: other_way/2 private equations",
                              "prolog: middle/2 private equations",
                              "prolog: loop/1 private equations"},
        "class_answers": {"prolog: kind/2 chose class", "prolog: partial/2 chose class",
                          "prolog: reverse_kind/2 chose class", "prolog: switch/2 chose class"},
        "private_lengths": {"prolog: private length of 0 scalars and 9 expressions",
                            "prolog: private length of 2 scalars and 2 expressions",
                            "prolog: private length of 257 scalars and 0 expressions"},
        "grammar_scans": {"prolog: spaces/2 scanned 3 codes", "prolog: caps/2 scanned 2 codes",
                          "prolog: figures/2 scanned 3 codes", "prolog: blanks/2 scanned 4 codes",
                          "prolog: symbols/2 scanned 4 codes", "prolog: blanks/2 scanned 5 codes",
                          "prolog: caps/2 scanned 4 codes",
                          "prolog: prefix_a/2 scanned 1 code"},
        "grammar_words": {"prolog: chunk/3 word empty", "prolog: as_name/3 word read",
                          "prolog: as_text/3 word read", "prolog: renamed/3 word read",
                          "prolog: via_part/3 word read", "prolog: trimmed/5 word read",
                          "prolog: spaced/5 fused final word", "prolog: spaced/5 word read",
                          "prolog: stop_at_lambda/3 word read", "prolog: repeat_pass/6 word read"},
        "grammar_groups": {"prolog: expression/3 read group", "prolog: tree/5 read group",
                           "prolog: angles/3 read group"},
    }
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
        if name == "guarded_results":
            # A single outer clause reaches two inner occurrences. The
            # other clauses exercise completed rejection and a handoff.
            required = {"entry: branch/2 single", "entry: branch/2 multiple",
                        "entry: both/2 multiple", "entry: incomplete/2 declined"}
            if mode != "eager":
                required |= {"entry: none/2 empty", "entry: ordered/3 single"}
            if mode == "auto":
                required.add("prolog: ends/2 compiled")
            missing = required - set(done.stderr.splitlines())
            if missing:
                return False, f"{name} {mode}: missing choices {sorted(missing)}"
        if name == "private_equations":
            excluded = {"one_more", "public", "other_branch", "not_adjacent", "touches", "inside"}
            wrong = {f"prolog: {rule}/2 private equations" for rule in excluded} & decisions
            if wrong:
                return False, f"{name}: observed middle variable {sorted(wrong)}"
        if name == "class_answers":
            excluded = {"uncommitted", "different", "mistaken"}
            wrong = {f"prolog: {rule}/2 class answers" for rule in excluded} & decisions
            if wrong:
                return False, f"{name}: unsafe class dispatch {sorted(wrong)}"
        if name == "grammar_scans":
            excluded = {"choices", "uncommitted", "early", "noisy", "overlap", "too_soon",
                        "twice", "alias", "crossing"}
            wrong = {f"prolog: {rule}/2 regular grammar" for rule in excluded} & decisions
            if wrong:
                return False, f"{name}: unsound scanner selection {sorted(wrong)}"
        if name == "grammar_words":
            excluded = {"touch/3", "alternative/3", "same_tail/3", "recorded/3",
                        "early_choice/3", "alias_result/4"}
            wrong = {f"prolog: {rule} fused {kind}" for rule in excluded
                     for kind in ("word", "final word")} & decisions
            if wrong:
                return False, f"{name}: unsound word selection {sorted(wrong)}"
        if name == "grammar_groups":
            excluded = {"talk", "ambiguous", "wrapped"}
            wrong = {f"prolog: {rule}/3 delimited grammar" for rule in excluded} & decisions
            if wrong:
                return False, f"{name}: unsound group selection {sorted(wrong)}"
        if mode == "eager":
            missing = expected[name] - decisions
            if missing:
                return False, f"{name}: missing decisions {sorted(missing)}"
    return len(set(outputs)) == 1, f"{name}: {outputs[0].strip()} in all three modes"


def expanded(profile):
    query = ("skip_codes([97,98,97,77],R),write(R),nl,"
             "findall(X,uncommitted([97,97,77],X),L),write(L),nl,halt.")
    for mode in ("0", "auto", "eager"):
        done = subprocess.run([CETTA, "--lang", "prolog", "--profile", profile, "--query",
                               query, "grammar_expanded.pl"], cwd=ROOT, stdin=subprocess.DEVNULL,
                              capture_output=True, text=True,
                              env={**os.environ, "CETTA_PREPARED_PURE_NATIVE": mode,
                                   "CETTA_PREPARED_PURE_DEBUG": "1"})
        if done.returncode or done.stdout != "[77]\n[[77],[97,77],[97,97,77]]\n":
            return False, f"{profile} {mode}: {done.stdout} {done.stderr[-400:]}"
        if "uncommitted/2 regular grammar" in done.stderr:
            return False, f"{profile}: compiled a choice as a scanner"
        if mode == "eager" and "skip_codes/2 scanned 3 codes" not in done.stderr:
            return False, f"{profile}: missing deterministic scan"
    return True, f"{profile}: direct difference lists preserve committed and shorter prefixes"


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
jobs.append((prefixes, "guarded_results"))
jobs.append((prefixes, "private_prefixes"))
jobs.append((prefixes, "private_equations"))
jobs.append((prefixes, "private_lengths"))
jobs.append((prefixes, "class_answers"))
jobs.append((prefixes, "grammar_scans"))
jobs.append((prefixes, "grammar_words"))
jobs.append((prefixes, "grammar_groups"))
jobs += [(expanded, mode) for mode in ("iso", "iso-strict")]
jobs += [(cleanups, programs) for programs in PROGRAMS]
results = list(ordered_cases(lambda job: job[0](job[1]), jobs, args.jobs))
for right, text in results:
    print("PASS" if right else "FAIL", text)
sys.exit(not all(right for right, _ in results))
