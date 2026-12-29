#!/usr/bin/env python3
"""A command can spend less than its typed session allows. Only complete answers enter the table."""

import argparse
import json
from pathlib import Path
import subprocess

from firing_observations import COMPILER, ROOT
from guest_derivations import forms


SOURCE = ROOT / "tests/proof_checkers/open.module"
CUT = "((asked incomplete (terms w 1)))"
BAD = '(invalid "error: 1:26: expected (budget N) with a nonnegative integer")'
QUESTIONS = [
    ('command (s) (ask w (projected ("A")) (budget 0))', CUT),
    ('command (s) (ask w (projected ("A")) (budget 1))', CUT),
    *[(f'command (s) (ask w (projected ("A")) ({clause}))', BAD)
      for clause in ("budget -1", "budget 10 20", "budget extra", "extra 10")],
    ('command (s) (ask w (nested ("A")) (budget 1))', CUT),
    ('ask (s) w (known ("A"))', '(asked empty (terms w 1))'),
    # A full retry starts at entry one. No earlier attempt allocated it.
    ('ask (s) w (projected ("A"))', '(asked answered (terms w 1 "A" (app "@tuple" 1)) (2))'),
    ('ask (s) w (known ("A"))', '(asked empty (terms w 3))'),
    # Publication is explicit in the typed reader. Reuse its returned value.
    ('given (s) X (known (of w 2))', '(given X)'),
    ('ask (s) w (known ("A"))', '(asked answered (terms w 3))'),
    ('command (s) (ask w (projected ("A")) (budget 400000))', '((asked answered (terms w 3) (2)))'),
    ('ask (s) w (nested ("A"))', '(asked answered (terms w 3))'),
    ('ask (s) w (undecided ("A"))', '(asked undecided (terms w 3))'),
]
CAPPED = [
    ('command (s) (ask w (projected ("A")) (budget 400000))', CUT),
    ('command (s) (ask w (nested ("A")) (budget 400000))', CUT),
    ('ask (s) w (projected ("A"))', '(asked incomplete (terms w 1))'),
]


def run(binary, program, signature, language, budget, checks):
    body = [f'''!(import! &self tcalc)
!(import! &self fs)
!(bind! &session (new-state none))
(= (s) (get-state &session))
!(let* (($text (fs:read-text {json.dumps(str(program))}))
        ($table (fs:read-text {json.dumps(str(signature))}))
        ($opened (tcalc:open (typed $text $table) "budget={budget},again=400000")))
   (change-state! &session $opened))''']
    for command, _ in checks:
        body.append(f'!(println! (case (tcalc:{command}) (((Error $op $msg) (invalid $msg)) ($ok $ok))))')
    result = subprocess.run([binary, "--lang", language, "--profile", "extended", "--no-results",
                             "-e", "\n".join(body)], cwd=ROOT, capture_output=True, text=True, timeout=30)
    assert not result.returncode and not result.stderr, (language, result.stderr)
    for (command, want), got in zip(checks, forms(result.stdout), strict=True):
        assert [got] == forms(want), (language, budget, command, want, got)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    program, signature = work / "commands.tcalc", work / "commands.signature"
    for path in (program, signature):
        path.unlink(missing_ok=True)
    result = subprocess.run([binary, "--no-results", "--lang", "petta", "--profile", "extended",
                             COMPILER, "--signature", signature, program, SOURCE, "Commands", "Answers"],
                            cwd=ROOT, text=True, capture_output=True, timeout=90)
    assert not result.returncode and not result.stderr, (result.stderr, result.stdout)
    assert program.is_file() and signature.is_file()
    for language in ("petta", "he"):
        run(binary, program, signature, language, 400000, QUESTIONS)
        run(binary, program, signature, language, 1, CAPPED)
        print(f"{language} checked {len(QUESTIONS) + len(CAPPED)} command limits, retries and table effects.")


if __name__ == "__main__":
    main()
