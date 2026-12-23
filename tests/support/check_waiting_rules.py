#!/usr/bin/env python3
"""Rules that wait at a space, in PeTTa and in HE.

Every program under tests/waiting is run by each language that has it, under each
of its profiles and on several workers, and must print the same: who was served,
which messages are left and how many rules still wait.  Programs in petta/ or he/
say what only that language can."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1] / "waiting"
PROFILES = {
    "petta": ("", "extended", "ai"),
    "he": ("", "he-compat", "he-dtt", "extended", "ai"),
}
# Branches are functions of these profiles only.
ONLY = {"he/branches": ("extended", "ai")}
# An uncaught error of PeTTa's ends the run with status 2.
STATUS = {"petta/failing": 2}


def programs(language):
    shared = sorted(p for p in ROOT.glob("*.metta"))
    return shared + sorted((ROOT / language).glob("*.metta"))


def run(binary, language, profile, workers, program):
    name = str(program.relative_to(ROOT).with_suffix(""))
    with tempfile.TemporaryDirectory(prefix="cetta-waiting-", dir=os.environ.get("TMPDIR")) as folder:
        text = program.read_text()
        if "STORE_PATH" in text:
            (Path(folder) / "store").mkdir(mode=0o700)
            program = Path(folder) / program.name
            program.write_text(text.replace("STORE_PATH", str(Path(folder) / "store")))
        command = [binary, "--lang", language, "--num-threads", str(workers), "--no-results"]
        if profile:
            command[3:3] = ["--profile", profile]
        done = subprocess.run(command + [str(program)], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=120)
    expected = (ROOT / (name + ".expected")).read_text()
    if done.returncode == STATUS.get(name, 0) and done.stdout == expected:
        return None
    return (f"FAIL: {name} in {language} {profile or 'default'} on {workers} worker(s), status {done.returncode}\n"
            f"expected:\n{expected}got:\n{done.stdout}")


def prompt(binary, language):
    """At the prompt a rule gets its turn before the next line is read, and one
    that fails costs neither the session nor the rules that come after it."""
    lines = """!(import! &self waiting)
!(bind! &q (new-space))
!(await (transform &q (take (a $x)) (println! (one $x))))
!(add-atom &q (a 1))
!(println! after-the-first)
!(await (transform &q (take (b $x)) (let $tenth (/ 10 $x) (println! (tenth $tenth)))))
!(add-atom &q (b 0))
!(println! after-the-failure)
!(await (transform &q (take (c $x)) (println! (three $x))))
!(add-atom &q (c 1))
:quit
"""
    done = subprocess.run([binary, "--repl", "--lang", language], input=lines, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True, timeout=120)
    said = [line for line in done.stdout.splitlines()
            if line.startswith(("(one", "after", "(three", "(WaitingRuleFailedV1", "(Error"))]
    order = ["(one 1)", "after-the-first", "zero", "after-the-failure", "(three 1)"]
    if done.returncode == 0 and len(said) == len(order) and all(
            line == want or (want == "zero" and "zero" in line.lower()) for line, want in zip(said, order)):
        return None
    return f"FAIL: rules at the prompt in {language}, status {done.returncode}\n{done.stdout}{done.stderr}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    options = parser.parse_args()
    binary = str(options.binary.resolve())
    runs = []
    for language, profiles in PROFILES.items():
        for program in programs(language):
            name = str(program.relative_to(ROOT).with_suffix(""))
            workers = (1, 2, 4, 8) if name.endswith("branches") else (1, 4)
            runs += [(binary, language, profile, count, program)
                     for profile in ONLY.get(name, profiles) for count in workers]
    with ThreadPoolExecutor(options.jobs) as pool:
        failures = [text for text in pool.map(lambda case: run(*case), runs) if text]
        failures += [text for text in pool.map(lambda language: prompt(binary, language), PROFILES) if text]
    assert not failures, "\n".join(failures[:int(os.environ.get("SHOW", 4))]) + f"\n{len(failures)} of {len(runs) + len(PROFILES)} runs"
    print(f"PASS: waiting rules fire once, in order, with what they left, in {len(runs)} runs of PeTTa and HE")


if __name__ == "__main__":
    main()
