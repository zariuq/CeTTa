#!/usr/bin/env python3
"""Check constructors, indexed fields and lexical contexts by native Transform matching."""
import argparse
import json
from pathlib import Path
import tempfile

from guest_transform import NO_RUN, run, verify
from test_gslt_diagnostics import invoke
from transform_program import check_program

# Each positive shares most of its syntax with a malformed sibling.
CASES = {
    "gslt/FullLambda": [
        ('"Term" ("Lam" (x. x))', '"Unused" ("Lam" (x. x))'),
        ('"Term" ("Lam" (x. ("Lam" (y. x))))', '"Term" ("Lam" (x. ("Lam" (y. z))))'),
        ('"Term" ("Lam" (x. ("Lam" (y. ("App" x y)))))', '"Term" ("Lam" (x. ("Lam" (y. ("App" x)))))'),
        ('"Term" ((Free "Term") "n")', '"Term" ((Free "Typo") "n")'),
        ('"Term" ("App" ((Free "Term") "p") ("Ok"))', '"Typo" ((Free "Typo") "p")'),
        ('(Arrow "Term" "Term") (x. x)', '(Arrow "Term" "Typo") (x. x)'),
    ],
    "gslt/IndexedArrow": [
        ('"Nat" ("Zero")', '"Unused" ("Zero")'),
        ('("Vec" ("Nat") ("Zero")) ("Inspect" ("Nat") (x. ("Zero")))',
         '("Vec" ("Nat") ("Zero")) ("Inspect" ("Nat") ("Zero"))'),
        ('(Pi "Type" (a. (Arrow a a))) (t. (x. x))',
         '(Pi "Type" (a. (Arrow a a))) (t. (x. t))'),
        ('((Free "Type") "A") ((Free ((Free "Type") "A")) "x")',
         '((Free "Type") "A") ((Free ((Free "Type") "B")) "x")'),
    ],
    "gslt/IndexedNatVec": [
        ('("Vec" ("Nat") ("Zero")) ("Nil" ("Nat"))',
         '("Vec" ("Nat") ("Zero")) ("Nil" ("Zero"))'),
        ('("Vec" ("Nat") ("Succ" ("Zero"))) ("Cons" ("Nat") ("Zero") ("Zero") ("Nil" ("Nat")))',
         '("Vec" ("Nat") ("Zero")) ("Cons" ("Nat") ("Zero") ("Zero") ("Nil" ("Nat")))'),
        ('(Vec "Nat") ((Vec "Nat") ("Zero") ("Succ" ("Zero")))', '(Vec "Nat") ((Vec "Nat") ("Wrong"))'),
    ],
    "ordered/IndexedScopes": [
        ('(Pi "Nat" (n. ("TagValue" n))) (i. ("Tag" i))',
         '(Pi "Nat" (n. ("TagValue" n))) (i. ("Tag" ("Zero")))'),
    ],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    binary = args.binary.resolve(strict=True)
    with tempfile.TemporaryDirectory(dir=args.work.resolve()) as folder:
        for page, probes in CASES.items():
            previous = None
            for dialect in ("petta", "he"):
                output = Path(folder) / (dialect + Path(page).name + ".tcalc")
                script = f'''!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)
!(println!
  (case (gslt:compile-formations "tests/tcalc/modules/{page}.module" "" LNil)
    (((Compiled $rules 0 $text) (let () (fs:write {json.dumps(str(output))} $text) $rules))
     ($other $other))))'''
                count = invoke(binary, "--lang", dialect, "--profile", "extended", "--no-results",
                               "-e", script).strip()
                assert count.isdecimal() and output.is_file(), (page, dialect, count)
                program = output.read_text()
                check_program(program, page, dialect, int(count))
                assert previous is None or previous == program
                previous = program
                for positive, negative in probes:
                    request = "(formation " + positive + ")"
                    result = run(binary, program, request, 10000, record=True, limit=10)
                    assert result.answer == "formed", (page, dialect, positive, result)
                    assert not verify(binary, program, request, result, 10000, limit=10)
                    wrong = run(binary, program, "(formation " + negative + ")", 10000, limit=10)
                    assert wrong.fault == NO_RUN, (page, dialect, negative, wrong)
    print(sum(map(len, CASES.values())), "formation pairs verified in each dialect")


if __name__ == "__main__":
    main()
