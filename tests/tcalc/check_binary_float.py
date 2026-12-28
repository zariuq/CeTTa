#!/usr/bin/env python3
"""Compare the guest binary arithmetic with an exact tiny grid and binary64."""

import argparse
from fractions import Fraction
import math
import operator
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

from check_petta_definition import ROOT, Writer, term
from check_petta_ho import enc_bool, enc_digits, enc_z


MODULE = ROOT / "langdef/definitions/ho/BinaryFloat.module"
OPS = {"floatAdd": operator.add, "floatSub": operator.sub, "floatMul": operator.mul,
       "floatDiv": operator.truediv, "floatLess": operator.lt}


def binary(precision, limit):
    return f'("binary" {enc_digits(precision)} {enc_z(limit)})'


BINARY64 = binary(53, 1024)
TINY = binary(3, 2)
# Positive half of the 3-bit grid, including zero and a final overflow
# point. The index parity is the parity of the stored low significand bit.
GRID = tuple(Fraction(i, 4) for i in (*range(9), 10, 12, 14, 16))


def tiny_round(x, negative_zero=False):
    nearest = min(range(len(GRID)), key=lambda i: (abs(GRID[i] - abs(x)), i % 2))
    magnitude = math.inf if nearest == len(GRID) - 1 else float(GRID[nearest])
    return -magnitude if x < 0 or (not x and negative_zero) else magnitude


def negative(x):
    return math.copysign(1, x) < 0


def tiny_result(name, operation, x, y):
    if name == "floatDiv" and not y:
        return None
    result = operation(Fraction(x), Fraction(y))
    if name == "floatLess":
        return result
    if name in ("floatAdd", "floatSub"):
        # A nonzero cancellation is +0. The sign of a sum of zeros is
        # negative exactly when both summands are negative zeros.
        signed = not x and not y and negative(x) and (negative(y) == (name == "floatAdd"))
    else:
        signed = negative(x) != negative(y)
    return tiny_round(result, signed)


def operand(x):
    if math.isinf(x):
        return '("infinity" ("On"))' if x < 0 else '("infinity" ("Off"))'
    return Writer.floating(repr(float(x)))


def expected(value):
    """Reconstruct the unique output using integer ratios independently of the input encoder."""
    if value is None:
        return None
    if isinstance(value, bool):
        return enc_bool(value)
    if not value or math.isinf(value):
        kind = "zero" if not value else "infinity"
        return f'("{kind}" ("{"On" if negative(value) else "Off"}"))'
    m, denominator = value.as_integer_ratio()
    trailing = (abs(m) & -abs(m)).bit_length() - 1
    power = trailing + 1 - denominator.bit_length()
    return f'("dyadic" {enc_z(m >> trailing)} {enc_z(power)})'


def tiny_cases():
    # All ordered pairs, both zero signs, subnormals and both signs of overflow.
    values = [sign * float(x) for sign in (-1, 1) for x in GRID[:-1]]
    for x in values:
        for y in values:
            for name, operation in OPS.items():
                answer = tiny_result(name, operation, x, y)
                yield f"{name} {TINY} {operand(x)} {operand(y)}", expected(answer)
    # Exact midpoints and points one quarter-unit to either side. Values
    # near zero exercise rounding inputs finer than the representable grid.
    for m in range(-65, 66):
        yield f"roundBinary {TINY} {enc_z(m)} {enc_z(-4)}", expected(tiny_round(Fraction(m, 16)))


def binary64_cases():
    yield "binary64", BINARY64
    tiny = math.ulp(0.0)
    normal = sys.float_info.min
    largest = sys.float_info.max
    below_one = math.nextafter(1.0, 0.0)
    above_one = math.nextafter(1.0, 2.0)
    pairs = [
        (0.0, 0.0), (-0.0, 0.0), (0.0, -0.0), (-0.0, -0.0),
        (-0.0, -3.0), (0.0, -3.0), (1.0, -0.0), (-1.0, 0.0),
        (1.0, 2.0**-53), (above_one, 2.0**-53), (1.0, 2.0**-54),
        (below_one, 2.0**-54), (1.0, -1.0), (1.0, 3.0), (0.1, 0.7),
        (tiny, 0.5), (-tiny, 0.5), (tiny, -2.0), (3*tiny, 2.0), (5*tiny, 2.0),
        (tiny, tiny), (normal, tiny), (normal - tiny, tiny), (normal, below_one),
        (normal, above_one), (normal, 3.0), (-normal, 3.0), (tiny, largest),
        (largest, largest), (-largest, largest), (largest, -largest),
        (largest, tiny), (largest, 2.0**970), (largest, below_one * 2.0**970),
        (largest, below_one), (largest, above_one), (-largest, 0.5),
    ]
    rng = random.Random(20261228)

    def random_finite():
        while True:
            x = struct.unpack(">d", rng.getrandbits(64).to_bytes(8, "big"))[0]
            if math.isfinite(x):
                return x

    pairs.extend((random_finite(), random_finite()) for _ in range(24))
    for x, y in pairs:
        for name, operation in OPS.items():
            answer = None if name == "floatDiv" and not y else operation(x, y)
            yield f"{name} {BINARY64} {operand(x)} {operand(y)}", expected(answer)
    for name in OPS:
        for x, y in ((math.inf, 1.0), (0.0, -math.inf)):
            yield f"{name} {BINARY64} {operand(x)} {operand(y)}", None


def compile_arithmetic(cetta, work):
    out = work / "arithmetic.tcalc"
    source = work / "arithmetic.metta"
    source.write_text(f'''!(import! &self "{ROOT}/lib/tcalc_gslt_transform.metta")
!(import! &self (library fs))
!(case (gslt:compile-transform "{MODULE}" "Arithmetic" LNil)
  (((Compiled $rules $frames $text) (fs:write "{out}" $text))
   ($refused (println! $refused))))
''')
    run = subprocess.run([cetta, "--quiet", "--lang", "petta", "--profile", "extended", source],
                         cwd=ROOT, capture_output=True, text=True, timeout=300)
    if run.returncode or not out.is_file():
        raise SystemExit(f"Arithmetic did not compile. {run.stdout[-500:]}{run.stderr[-500:]}")
    return out.read_text()


def check(cetta, program, cases, batch):
    for offset in range(0, len(cases), batch):
        questions = cases[offset:offset + batch]
        text = program + "\n" + "".join(f"(query {q})\n" for q, _ in questions)
        run = subprocess.run([cetta, "--lang", "tcalc", "--profile", "budget=20000000", "/dev/stdin"],
                             input=text, cwd=ROOT, text=True, capture_output=True, timeout=180)
        if run.returncode or run.stderr:
            raise SystemExit(f"Arithmetic search failed. {run.stderr[-500:]}{run.stdout[-500:]}")
        index, answers = 0, []
        for line in run.stdout.splitlines():
            if line.startswith("(evidence "):
                continue
            if index >= len(questions):
                raise SystemExit(f"Unexpected output after the last question. {line}")
            query, answer = questions[index]
            name = query.split()[0]
            if line.startswith(f"(answer {name} "):
                answers.append(term(line)[2])
                continue
            verdict = "refused" if answer is None else "answered"
            wanted = [] if answer is None else [("arguments", term(answer))]
            if line != f"(queried {name} {verdict})" or answers != wanted:
                raise SystemExit(f"{query}\nExpected {verdict} {wanted}\nGot {line} {answers}")
            index += 1
            answers = []
        if index != len(questions):
            raise SystemExit(f"Missing verdict for {questions[index][0]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path, nargs="?")
    args = parser.parse_args()
    cetta = args.cetta.resolve(strict=True)
    if args.work:
        args.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=args.work) as tmp:
        program = compile_arithmetic(cetta, Path(tmp).resolve())
        for label, cases, batch in (("3-bit", list(tiny_cases()), 128),
                                    ("binary64", list(binary64_cases()), 16)):
            check(cetta, program, cases, batch)
            print(f"PASS {label} arithmetic, {len(cases)} queries including "
                  f"{sum(answer is None for _, answer in cases)} refusals")


if __name__ == "__main__":
    main()
