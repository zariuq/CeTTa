#!/usr/bin/env python3
"""Every setting of the PeTTa match decision answers as the default does.

The match decision only chooses which equations a call tries; head matching
decides.  So under each setting (index, conjunctive, verify, linear, off) a
program gives the answers it gives under the default: its effects in order
and each query's answers as a bag (tests/support/compare_answers.py), with
the same exit status.  Under verify the decision's rejections are checked by
the matcher as well, and a rejected equation that matches stops the run.

Each program runs in the profiles that it is written for, which the texts
beside it say: NAME.extended.expected is the extended profile's,
NAME.default.expected or NAME.plain.expected the stable one's, NAME.expected
both's.  A run has to end within the timeout, in seconds of processor time.
A program whose output varies between two default runs (a clock, an address)
is compared on the lines that do not vary, where both runs have as many
lines; one whose line count varies is reported as unsteady and not compared.
Where branches run in parallel, the one that ends first can differ from run to
run: a program that does not agree is compared again on one thread, which runs
them in order, and what it shows there counts.

With --corpus, the PeTTa example corpus (scripts/petta_corpus_manifest.py)
runs too, in both profiles under every setting, as its own targets run it:
each example must be judged under each setting as under the default, with
the same output where its oracle does not pass it.

usage: check_petta_match_decision_modes.py --cetta BIN [--jobs N]
           [--timeout S] [--skip PROGRAM]
           [--corpus PETTA_DIR [--corpus-out DIR]] [PROGRAM...]
Without programs, every tests/petta program with such a text beside it; a
named program without one runs in both profiles.
Exit status 0 when every run ends and every setting agrees with the default,
1 otherwise."""
import argparse
import concurrent.futures
import csv
import os
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COMPARE = ROOT / "tests/support/compare_answers.py"
CORPUS_TOOL = ROOT / "scripts/petta_corpus_manifest.py"
CORPUS_MANIFEST = ROOT / "tests/petta/corpus/manifest.json"
SETTINGS = ("index", "conjunctive", "verify", "linear", "off")
PROFILES = (("stable", ()), ("extended", ("--profile", "extended")))
TEXTS = {"stable": (".default.expected", ".plain.expected", ".expected"),
         "extended": (".extended.expected", ".expected")}


def written_for(program):
    """The profiles that a text beside PROGRAM is for."""
    return [(profile, flags) for profile, flags in PROFILES
            if any(program.with_suffix(text).is_file()
                   for text in TEXTS[profile])]


def run(cetta, flags, program, setting, timeout):
    """PROGRAM's exit status and output, or None where it is killed because
    it has not ended after TIMEOUT seconds of processor time.  One that waits
    without working gets ten times as long by the clock."""
    environment = os.environ.copy()
    environment["CETTA_PETTA_MATCH_DECISION"] = setting
    try:
        done = subprocess.run(
            ["sh", "-c", 'ulimit -t "$0"; exec "$@"', str(timeout),
             *cetta, "--lang", "petta", *flags, str(program)], cwd=ROOT,
            env=environment, stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=10 * timeout)
    except subprocess.TimeoutExpired:
        return None
    if done.returncode in (-signal.SIGKILL, -signal.SIGXCPU):
        return None
    return (done.returncode,
            done.stdout.decode("utf-8", "replace"),
            done.stderr.decode("utf-8", "replace"))


def same_as_bags(cetta, flags, program, setting, reference, output, timeout):
    """Whether OUTPUT, the program's under SETTING, agrees with REFERENCE as
    answers: effects in order, each query's answers as a bag."""
    with tempfile.TemporaryDirectory(prefix="match-decision-modes.") as work:
        expected = Path(work) / "expected"
        actual = Path(work) / "actual"
        expected.write_text(reference, encoding="utf-8")
        actual.write_text(output, encoding="utf-8")
        environment = os.environ.copy()
        environment["CETTA_PETTA_MATCH_DECISION"] = setting
        try:
            done = subprocess.run(
                [sys.executable, str(COMPARE), "--lang", "petta",
                 "--program", str(program), "--expected", str(expected),
                 "--actual", str(actual), "--cetta", *cetta, "--lang", "petta",
                 *flags], cwd=ROOT, env=environment,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                timeout=10 * timeout)
        except subprocess.TimeoutExpired:
            return False
        return done.returncode == 0


def varying_lines(first, second):
    """The lines that differ between two default runs of as many lines, or
    None where their line counts differ."""
    a, b = first.splitlines(), second.splitlines()
    if len(a) != len(b):
        return None
    return {i for i, (x, y) in enumerate(zip(a, b)) if x != y}


def same_outside(reference, output, varying):
    a, b = reference.splitlines(), output.splitlines()
    return len(a) == len(b) and all(
        x == y for i, (x, y) in enumerate(zip(a, b)) if i not in varying)


def check_program(cetta, program, timeout):
    """(program, profile, verdict, detail) for each profile and setting."""
    results = []
    for profile, flags in written_for(program) or PROFILES:
        first = run(cetta, flags, program, "", timeout)
        second = run(cetta, flags, program, "", timeout) if first else None
        if first is None or second is None:
            results.append((program, profile, "no end", "default"))
            continue
        varying = set()
        if first[:2] != second[:2] and not (
                first[0] == second[0] and same_as_bags(
                    cetta, flags, program, "", first[1], second[1], timeout)):
            varying = varying_lines(first[1], second[1]) \
                if first[0] == second[0] else None
            if varying is None:
                results.append((program, profile, "unsteady", "default"))
                continue
        for setting in SETTINGS:
            got = run(cetta, flags, program, setting, timeout)
            if got is None:
                results.append((program, profile, "no end", setting))
            elif got[0] != first[0]:
                fatal = next((line for line in got[2].splitlines()
                              if line.startswith("fatal:")), "")
                results.append((program, profile, "differs",
                                f"{setting}: exit {got[0]}, default exit "
                                f"{first[0]} {fatal}".rstrip()))
            elif varying:
                verdict = "agrees" if same_outside(first[1], got[1], varying) \
                    else "differs"
                results.append((program, profile, verdict,
                                f"{setting} (lines varying by run: "
                                f"{len(varying)})"))
            elif got[1] == first[1] or same_as_bags(
                    cetta, flags, program, setting, first[1], got[1], timeout):
                results.append((program, profile, "agrees", setting))
            else:
                results.append((program, profile, "differs", setting))
    return results


def check_in_order(cetta, program, timeout):
    """check_program, on one thread where the program does not agree."""
    results = check_program(cetta, program, timeout)
    if all(verdict == "agrees" for _, _, verdict, _ in results):
        return results
    return [(name, profile, verdict, f"{detail}, on one thread")
            for name, profile, verdict, detail in check_program(
                [*cetta, "--num-threads", "1"], program, timeout)]


def corpus_run(cetta, petta_dir, out, setting):
    environment = os.environ.copy()
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["CETTA_PETTA_SEARCH_MACHINE"] = "1"
    environment["CETTA_PETTA_MATCH_DECISION"] = setting
    with open(out.with_suffix(".log"), "w", encoding="utf-8") as log:
        done = subprocess.run(
            [sys.executable, str(CORPUS_TOOL), "compare",
             "--petta-dir", str(petta_dir), "--manifest", str(CORPUS_MANIFEST),
             "--cetta", str(cetta), "--out", str(out)],
            cwd=ROOT, env=environment, stdin=subprocess.DEVNULL,
            stdout=log, stderr=subprocess.STDOUT)
    statuses = {}
    results = out / "results.tsv"
    if results.is_file():
        with results.open(encoding="utf-8", newline="") as stream:
            for record in csv.DictReader(stream, delimiter="\t"):
                statuses[record["example"]] = record["status"]
    return done.returncode, statuses


def corpus_output(out, name):
    path = out / "actual" / f"{name}.stdout"
    return path.read_text(encoding="utf-8") if path.is_file() else None


def check_corpus(cetta, petta_dir, out_root, jobs):
    """(profile, setting, verdict, detail) for each corpus example that a
    setting judges otherwise than the default, or answers otherwise where
    its oracle fails it; and the count of examples compared."""
    wrapper = out_root / "cetta-extended"
    wrapper.write_text(
        "#!/bin/sh\nexec \"$CETTA_MODES_BIN\" --profile extended \"$@\"\n",
        encoding="utf-8")
    wrapper.chmod(0o755)
    os.environ["CETTA_MODES_BIN"] = cetta[0]
    if len(cetta) > 1:
        raise SystemExit("--corpus takes a binary without arguments")
    runs = [(profile, setting) for profile, _ in PROFILES
            for setting in ("",) + SETTINGS]
    binaries = {"stable": Path(cetta[0]), "extended": wrapper}
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        done = dict(zip(runs, pool.map(
            lambda key: corpus_run(binaries[key[0]], petta_dir,
                                   out_root / f"{key[0]}-{key[1] or 'default'}",
                                   key[1]), runs)))
    findings, compared = [], 0
    for profile, _ in PROFILES:
        _, default = done[(profile, "")]
        if not default:
            findings.append((profile, "default", "differs",
                             "the corpus did not run"))
            continue
        base = out_root / f"{profile}-default"
        for setting in SETTINGS:
            _, statuses = done[(profile, setting)]
            out = out_root / f"{profile}-{setting}"
            for name, status in default.items():
                compared += 1
                got = statuses.get(name)
                if got != status:
                    findings.append((profile, setting, "differs",
                                     f"{name}: {got}, default {status}"))
                elif status != "PASS" and \
                        corpus_output(out, name) != corpus_output(base, name):
                    findings.append((profile, setting, "differs",
                                     f"{name}: {status} with other output"))
    return findings, compared


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cetta", required=True, nargs="+")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=30)
    parser.add_argument("--skip", type=Path, action="append", default=[])
    parser.add_argument("--corpus", type=Path)
    parser.add_argument("--corpus-out", type=Path)
    parser.add_argument("programs", nargs="*")
    arguments = parser.parse_args()
    cetta = [str(Path(arguments.cetta[0]).resolve()), *arguments.cetta[1:]]
    programs = [Path(p).resolve() for p in arguments.programs] or sorted(
        path for path in (ROOT / "tests/petta").glob("*.metta")
        if written_for(path))
    skipped = {path.resolve() for path in arguments.skip}
    for program in [path for path in programs if path in skipped]:
        programs.remove(program)
        print(f"SKIP: {program.name}")
    counts = {"agrees": 0, "differs": 0, "unsteady": 0, "no end": 0}
    failures = []
    with concurrent.futures.ThreadPoolExecutor(arguments.jobs) as pool:
        for results in pool.map(
                lambda program: check_in_order(cetta, program,
                                               arguments.timeout), programs):
            for program, profile, verdict, detail in results:
                counts[verdict] += 1
                if verdict == "agrees" and "," not in detail and \
                        "varying" not in detail:
                    continue
                name = program.relative_to(ROOT) \
                    if program.is_relative_to(ROOT) else program
                line = f"{verdict}: {name}, {profile} profile, {detail}"
                if verdict in ("differs", "no end"):
                    failures.append(line)
                else:
                    print(line)
    print(f"(PettaMatchDecisionModes programs {len(programs)} "
          f"agrees {counts['agrees']} differs {counts['differs']} "
          f"unsteady {counts['unsteady']} no-end {counts['no end']})")
    if arguments.corpus:
        keep = arguments.corpus_out is not None
        out_root = (arguments.corpus_out.resolve() if keep else Path(
            tempfile.mkdtemp(prefix="match-decision-corpus.",
                             dir=ROOT / "runtime")))
        out_root.mkdir(parents=True, exist_ok=True)
        findings, compared = check_corpus(
            cetta, arguments.corpus.resolve(), out_root, arguments.jobs)
        print(f"(PettaMatchDecisionModesCorpus comparisons {compared} "
              f"differs {len(findings)})")
        for profile, setting, verdict, detail in findings:
            failures.append(f"{verdict}: corpus, {profile} profile, "
                            f"{setting}: {detail}")
        if findings or keep:
            print(f"corpus runs kept in {out_root}")
        else:
            shutil.rmtree(out_root, ignore_errors=True)
    for failure in failures:
        print(f"FAIL: {failure}", file=sys.stderr)
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
