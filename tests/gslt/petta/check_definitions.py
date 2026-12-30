#!/usr/bin/env python3
"""The same questions to a definition as a program of PeTTa and as a program of Relay.

    check_definitions.py CETTA [NAME ...]

(gslt:to-metta "own" DIALECT PATH THEORY LNil) writes the judgments of a definition as
equations. Here PeTTa runs those for petta and Relay those for relay, and both have to
give the same answers, each as often. What the answers should be, the tests beside this
file say for PeTTa.
"""
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
HERE = "tests/gslt/petta/"
IDENTITY = '("Lam" (binding:scope (idx 0)))'
CASES = {
    "small": (HERE + "SmallPeTTa.module", "Small", [
        '(own:value ("If" ("True") ("Red") ("Blue")))', '(own:value ("If" ("True") ("Red") ("Loop")))',
        '(own:value ("If" ("Blue") ("Loop") ("Red")))', '(own:value ("If" ("Either" ("True") ("False")) ("Red") ("Blue")))',
        '(own:value ("Either" ("Red") ("Red")))', '(own:value ("None"))', '(own:value ("If" ("None") ("Red") ("Blue")))',
        '(own:value ("Quote" ("If" ("True") ("Red") ("Blue"))))', '(own:value ("Eval" ("Quote" ("If" ("False") ("Red") ("Blue")))))']),
    "exchanged": (HERE + "SmallPeTTa.module", "Exchanged", [
        '(own:value ("If" ("True") ("Red") ("Blue")))', '(own:value ("If" ("False") ("Red") ("Blue")))']),
    "answers": (HERE + "Answers.module", "Answers", [
        '(own:value ("Once" ("Either" ("Red") ("Red"))))', '(own:value ("Once" ("None")))',
        '(own:value ("Collapse" ("Either" ("Red") ("Red"))))', '(own:value ("Collapse" ("None")))',
        '(own:value ("Collapse" ("Either" ("Red") ("Blue"))))', '(own:value ("Else" ("Red") ("Blue")))', '(own:value ("Else" ("None") ("Blue")))']),
    "steps": (HERE + "Steps.module", "Steps", [
        '(own:leads ("Two" ("C") ("C")))', '(own:leads ("Two" ("A") ("C")))', '(own:far ("Two" ("C") ("C")))',
        '(own:opens ("Box" ("B")))', '(own:opens ("Box" ("C")))', '(own:stuck ("A"))', '(own:stuck ("B"))']),
    "lambda": ("tests/tcalc/modules/gslt/FullLambda.module", "FullLambda", [
        '(own:step ("App" %s ("Ok")))' % IDENTITY, "(own:step %s)" % IDENTITY,
        '(own:step ("Lam" (binding:scope ("App" ("Lam" (binding:scope ("App" (idx 0) (idx 1)))) (idx 0)))))',
        '(own:step ("Lam" (binding:scope ("App" ("Lam" (binding:scope ("Lam" (binding:scope (idx 1))))) (idx 0)))))',
        '(own:step ("App" ("App" {0} ("Ok")) ("App" {0} ("Ok"))))'.format(IDENTITY)]),
    "bags": (HERE + "Names.module", "Bags", [
        '(own:same ("Bag" ("A") ("B")) ("Bag" ("B") ("A")))', '(own:differ ("Bag" ("A") ("B")) ("Bag" ("B") ("A")))',
        '(own:put ("Box" ("A") (binding:scope ("Bag" ("B") (idx 0)))) ("A"))', '(own:put ("Box" ("A") (binding:scope ("Bag" (idx 0) ("A")))) ("B"))',
        '(own:without ("Bag" ("B") ("A")) ("Bag" ("B")))', '(own:agree ("A"))',
        # A variable of the run in a term gets no value there, wherever it stands.
        '(let $z (own:put ("Box" ("A") (binding:scope ("Pair" (idx 0) $y))) ("B")) (if (== $z ("Pair" ("B") $y)) unchanged $z))',
        '(let $z (own:put ("Box" ("A") (binding:scope ("Pair" $y (idx 0)))) ("B")) (if (== $z ("Pair" $y ("B"))) unchanged $z))',
        '(let $z (own:put ("Box" ("A") (binding:scope ("Pair" $y (idx 0)))) ("B")) (if (== $z ("Pair" $x ("B"))) unchanged another))']),
    "names": (HERE + "Names.module", "Shared", ['(own:one ("A"))', '(own:other ("A"))', '(own:twice ("A"))']),
}
PROGRAM = """!(import! &self (library gslt_petta))
!(import! &self (library fs))
!(let (MeTTa $count $texts) (gslt:to-metta "own" relay "%(path)s" "%(theory)s" LNil)
   (let* (($text (str:join "\\n" (gslt:list-to-tuple $texts))) ($_ (fs:write "%(relay)s" $text))) (println! (written $count))))
!(let $program (gslt:to-metta "own" petta "%(path)s" "%(theory)s" LNil) (gslt:define &self $program))
"""


def expressions(text):
    """The parts of one line of output at its top level."""
    found, depth, start = [], 0, 0
    for at, token in ((m.start(), m.group()) for m in re.finditer(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+', text)):
        if depth == 0:
            start = at
        depth += {"(": 1, ")": -1}.get(token, 0)
        if depth == 0:
            found.append(text[start:at + len(token)])
    return found


def run(cetta, dialect, file):
    done = subprocess.run([cetta, "--quiet", "--lang", dialect, file], capture_output=True, text=True, timeout=300, cwd=ROOT)
    return done.stdout.splitlines(), done.stderr


def answers(line):
    """A list of answers, each a text, with one name for the index of a bound variable.
    PeTTa prints its truth values in small letters."""
    inside = line.strip().removeprefix("[").removesuffix("]").strip().removeprefix("(answers ").removesuffix(")")
    return Counter({"true": "True", "false": "False"}.get(one, one) for one in expressions(inside[1:-1].replace("(binding:index ", "(idx ")))


def main():
    cetta, names = os.path.abspath(sys.argv[1]), sys.argv[2:] or list(CASES)
    wrong = 0
    with tempfile.TemporaryDirectory(prefix="check-definitions-") as folder:
        for name in names:
            path, theory, questions = CASES[name]
            relay, petta = os.path.join(folder, name + ".relay.metta"), os.path.join(folder, name + ".metta")
            with open(petta, "w") as out:
                out.write(PROGRAM % {"path": path, "theory": theory, "relay": relay})
                out.writelines("!(println! (answers (collapse %s)))\n" % question for question in questions)
            lines, errors = run(cetta, "petta", petta)
            there = [line.strip() for line in lines if line.startswith("(answers ")]
            with open(relay, "a") as out:
                out.writelines("\n!(let $all (definition:all (work:live %s)) (answers $all))" % question.replace("(idx ", "(binding:index ") for question in questions)
            here, more_errors = run(cetta, "relay", relay)
            if len(there) != len(questions) or len(here) != len(questions):
                print("FAIL: %s: %d and %d answers to %d questions\n%s%s" % (name, len(there), len(here), len(questions), errors[-600:], more_errors[-600:]))
                wrong += 1
                continue
            for question, one, other in zip(questions, there, here):
                if answers(one) != answers(other):
                    print("FAIL: %s %s\n  PeTTa %s\n  Relay %s" % (name, question, one, other))
                    wrong += 1
            print("%s: %d questions" % (name, len(questions)))
    print("PASS: definitions in PeTTa and in Relay" if not wrong else "%d differences" % wrong)
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
