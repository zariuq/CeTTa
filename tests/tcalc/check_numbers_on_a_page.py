#!/usr/bin/env python3
"""A strategy that lets the machine answer judgments about numbers.

The page numbers_on_a_page.module says with inferences what the next number, a sum, a comparison and an operation on
digits are. One strategy leaves these judgments to the inferences, another one names the operations that answer them.
Both programs have to give the answers that Python has. With the operations a number can have very many digits. A
strategy that says something wrong about the page is refused with a reason, and both dialects write the same program."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import random

from check_computed_numbers import DIGIT, MEANS, Runner, question, read, written
from check_computed_premises import compile_page

ALIKE = "the strategy gives a judgment another number of arguments"
COMPILED = [("Kernel", strategy, result) for strategy, result in {
    "ByInferences": {},
    "ByMachine": {},
    "ThreeDigits": {},
    "TwoDigits": "numbers are written with zero, twice a number and twice a number and one",
    "ZeroAsDigit": "a digit is a constructor with one argument",
    "DigitAsZero": "a digit in brackets is a constructor without an argument",
    "UnknownDigit": "a digit is a constructor with one argument",
    "UnknownJudgment": "the strategy speaks of an undeclared judgment",
    "TooFew": ALIKE,
    "AnotherResult": "the machine finds the arguments that are not given",
    "NotGiven": "the machine finds the arguments that are not given",
    "NotDerived": "the machine answers only what inferences derive",
    "SaidTwice": "one operation answers a judgment",
    "OneVariable": "a variable stands once among the known arguments",
    "TooFewParts": "a known argument is a variable or a constructor with a variable for each argument",
}.items()]
MEANS = {**MEANS, "nine": (1, lambda a: (9 * a,))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def compiled(dialect):
        jobs = [job for job in COMPILED if dialect == "petta" or job[1] in ("ByMachine", "ThreeDigits", "TooFewParts")]
        answers = compile_page(binary, work, dialect, jobs, "numbers_on_a_page.module")
        assert answers == {job[:2]: job[2] for job in jobs}, (dialect, answers)

    with ThreadPoolExecutor(2) as pool:
        list(pool.map(compiled, ("petta", "he")))
    programs = {strategy: (work / f"Kernel-{strategy}-petta.tcalc").read_text()
                for _, strategy, result in COMPILED if not isinstance(result, str)}
    for strategy in ("ByMachine", "ThreeDigits"):
        assert (work / f"Kernel-{strategy}-he.tcalc").read_text() == programs[strategy], strategy

    chance = random.Random(24)
    tables = [name for name in MEANS if name.startswith("gives")]
    judgments = ["next", "sum", "less", "nine", *tables]
    numbers = [*range(9), *(n for size in (63, 64, 65, 128) for n in (1 << size - 1, (1 << size) - 1, chance.getrandbits(size)))]
    cases = [(judgment, tuple(chance.choices(numbers, k=MEANS[judgment][0]))) for judgment in judgments for _ in range(60)]
    questions = [question(judgment, inputs) for judgment, inputs in cases]
    runner = Runner(binary, work, "--lang", "tcalc")
    for strategy, program in programs.items():
        for (judgment, inputs), (verdict, answers) in zip(cases, runner.ask(program, questions)):
            expected = MEANS[judgment][1](*inputs)
            found = [[read(part) for part in answer] for answer in answers]
            assert verdict == ("refused" if expected is None else "answered"), (strategy, judgment, inputs, verdict)
            assert found == ([] if expected is None else [[(n, True) for n in expected]]), (strategy, judgment, inputs, found)

    # With few steps for numbers of many digits the machine finds the answer, and the search through the digits is not
    # done. It does not say that there is no answer.
    a, b = (chance.getrandbits(100_000) | 1 << 99_999 for _ in range(2))
    long = [("nine", (a,)), ("sum", (a, b)), ("less", (min(a, b), max(a, b))), (f'gives ("Digitwise" {" ".join(DIGIT[:1] * 2)} {DIGIT[1]})', (a, b))]
    asked = [question(judgment, inputs) for judgment, inputs in long]
    for (judgment, inputs), (verdict, answers) in zip(long, runner.ask(programs["ByMachine"], asked, budget=20_000)):
        assert verdict == "answered" and answers == [tuple(map(written, MEANS[judgment][1](*inputs)))], (judgment, verdict)
    assert all(found == ("incomplete", []) for found in runner.ask(programs["ByInferences"], asked, budget=20_000))
    print(f"{len(programs)} programs agree with Python on {len(cases)} questions; {len(COMPILED) - len(programs)} strategies are refused")


if __name__ == "__main__":
    main()
