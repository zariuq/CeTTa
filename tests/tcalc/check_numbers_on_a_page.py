#!/usr/bin/env python3
"""Check arithmetic strategies on higher-order Transforms against Python.

The annotations describe arithmetic interfaces. Their defining clauses
supply every transition. check_computed_numbers.py tests the dedicated
binary-digits machine and its cost on 100,000-bit operands separately.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import random

from check_computed_numbers import MEANS, written
from check_computed_premises import compile_page
from check_contextual_gslt import run as invoke
from check_transform_allowances import question, run
from fixture_jobs import fixture_jobs
from transform_program import ROOT, compile_module, trees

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


def interfaces(binary, work):
    """Check the input and result counts independently of the annotation parser."""
    shapes = {}
    for operation, (count, function) in MEANS.items():
        if operation == "nine" or operation.startswith("gives "):
            continue
        args = (1, 2) if operation == "less" else (2, 1, 1)[:count]
        shapes[operation] = (0, count, len(function(*args)))
    shapes["digitwise"] = (3, 2, 1)
    calls = " ".join(f'(arithmetic:signature "{op}")' for op in shapes)
    code = f'''!(import! &self "{ROOT / 'lib/tcalc_gslt_computed.metta'}")
!(println! ({calls}))'''
    actual = invoke(binary, "--lang", "petta", "--profile", "extended", "--no-results", "-e", code)
    assert trees(actual) == [[["Natural", *map(str, shape)] for shape in shapes.values()]], actual

    natural = "(Zero); Even; Odd;"
    wrong = [
        ("AbsentOperation", natural, "sum(a, b, _)", "sum(a, b, _) by absentOperation",
         "an arithmetic annotation names a declared operation", "absentOperation"),
        ("WrongInputs", natural, "sum(a, b, _)", "sum(a, b, _) by next",
         "the operation takes another number of values", "next"),
        ("WrongOutputs", natural, "sum(a, b, _)", "sum(a, b, _) by quotient",
         "the operation gives another number of values", "quotient"),
        ("RepeatedConstructor", "(Zero); Even; Even;", "sum(a, b, _)", "sum(a, b, _) by sum",
         "even and odd are distinct constructors", "Even"),
        ("RepeatedBit", natural + " (Off); (Off);", "sum(a, b, _)", "sum(a, b, _) by sum",
         "the two bit constants are distinct", "Off"),
        ("MissingBits", natural, "gives(t, a, b, _)", "gives((Digitwise i j k), a, b, _) by digitwise",
         "a bit operation needs both bit constants", "digitwise"),
    ]
    template = (ROOT / "tests/tcalc/numbers_on_a_page.module").read_text()
    strategies = "".join(f"  Strategy {name} for Kernel {{ Given {{ {given}; }} Digits {{ {digits} }} "
                         f"Arithmetic {{ {row}; }} }}\n" for name, digits, given, row, _, _ in wrong)
    mutated = work / "Numbers.module"
    mutated.write_text(template.replace("  theory Kernel()", strategies + "  theory Kernel()"))
    for name, _, _, _, reason, detail in wrong:
        compile_module(binary, work, mutated, "Kernel", strategy=name, invalid=(reason, detail))
    print(f"{len(shapes)} numeric interfaces checked and {len(wrong)} malformed interfaces identified")


def compare(command, program, cases):
    for judgment, inputs in cases:
        expected = MEANS[judgment][1](*inputs)
        call = " ".join([judgment, *map(written, inputs)])
        request = question(call if judgment == "less" else call + " $r")
        rows, complete, work = run(command, program, request, 2_000_000)
        assert complete, (judgment, inputs, work)
        if expected is None:
            assert rows == [[["failed", "normal"]]], (judgment, inputs, rows)
        else:
            value = trees(written(expected[0]))[0] if expected else "yes"
            assert rows == [[["answer", value]]], (judgment, inputs, rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--runner", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    interfaces(binary, work)

    def compiled(dialect):
        jobs = [job for job in COMPILED if dialect == "petta" or job[1] in ("ByMachine", "ThreeDigits", "TooFewParts")]
        answers = compile_page(binary, work, dialect, jobs, "numbers_on_a_page.module")
        assert answers == {job[:2]: job[2] for job in jobs}, (dialect, answers)
        for theory, strategy, expected in jobs:
            path = work / f"{theory}-{strategy}-{dialect}.tcalc"
            assert path.exists() == isinstance(expected, dict), (dialect, strategy, path)

    with ThreadPoolExecutor(fixture_jobs(2)) as pool:
        list(pool.map(compiled, ("petta", "he")))
    programs = {strategy: (work / f"Kernel-{strategy}-petta.tcalc").read_text()
                for _, strategy, result in COMPILED if not isinstance(result, str)}
    for strategy in ("ByMachine", "ThreeDigits"):
        assert (work / f"Kernel-{strategy}-he.tcalc").read_text() == programs[strategy], strategy

    for name, program in programs.items():
        # A partial plan with open premises is not an executable program.
        completed = compile_module(binary, work, "tests/tcalc/numbers_on_a_page.module",
                                   "Kernel", strategy=name)
        assert completed == program == programs["ByInferences"], name

    chance = random.Random(24)
    tables = [name for name in MEANS if name.startswith("gives")]
    judgments = ["next", "sum", "less", "nine", *tables]
    numbers = [*range(9), *(n for size in (63, 64, 65, 128) for n in (1 << size - 1, (1 << size) - 1, chance.getrandbits(size)))]
    cases = [(judgment, tuple(chance.choices(numbers, k=MEANS[judgment][0]))) for judgment in judgments for _ in range(60)]
    command = [options.runner.resolve()] if options.runner else [binary, "--lang", "tcalc"]
    compare(command, programs["ByInferences"], cases)
    print(f"{len(programs)} identical Transform programs agree with Python on {len(cases)} questions. "
          f"{len(COMPILED) - len(programs)} invalid strategy declarations diagnosed separately.")


if __name__ == "__main__":
    main()
