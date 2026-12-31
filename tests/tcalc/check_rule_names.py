#!/usr/bin/env python3
"""Ask the questions about names and sorts in rules, about names in maps
between theories, about steps that no constructor of a rule shows, and
about terms that are printed and read again.

Each question of the MeTTa files prints one line. It says that all theories
of the question gave the answers that the file expects."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

from fixture_jobs import fixture_jobs

HERE = Path(__file__).resolve().parent


def ask(binary, script):
    questions = len(re.findall(r"^!\(println! ", script.read_text(), re.M))
    result = subprocess.run([binary, script], cwd=HERE.parents[1], capture_output=True, text=True)
    answers = [line for line in result.stdout.splitlines() if line not in ("true", "()", "")]
    wrong = [line for line in answers if not line.startswith("(as-expected ")]
    assert result.returncode == 0 and not wrong and len(answers) == questions, (
        script.name, result.returncode, len(answers), questions, wrong, result.stderr[-400:])
    return f"{script.name}: {questions} questions answered as expected."


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    options.work.mkdir(parents=True, exist_ok=True)
    scripts = [HERE / f"{name}.metta" for name in ("rule_names", "rule_name_maps", "hidden_moves", "undeclared_sorts")]
    with ThreadPoolExecutor(fixture_jobs(2)) as pool:
        for line in pool.map(lambda script: ask(options.cetta.resolve(), script), scripts):
            print(line)


if __name__ == "__main__":
    main()
