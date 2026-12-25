#!/usr/bin/env python3
"""Check that what the kernel of Lean costs does not grow with the digits of the numbers that a file computes with.

usage: check_number_growth.py CETTA PROGRAM
where PROGRAM is the compiled definition of the kernel.

files/matrix.ndjson says what is left of the product of two matrices, each of them one number. Where a matrix has four
times as many rows, there are four times as many steps, with numbers of sixteen times as many digits. A kernel that
went through the digits would do sixty-four times as much. Twice as much is allowed, in units and in processor time."""
from pathlib import Path
import os
import resource
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ROWS = 24                                               # of the matrices in the file
SIZES = (16, 32, 64)
PRIME = 2305843009213693951
RUNS = 3


def remainder(rows):
    """What the theorem of Matrix.lean has on its right side, for matrices with so many rows."""
    size = rows * rows
    firsts = ((1 << size) - 1) // ((1 << rows) - 1)
    left, right = ((base ** size >> 7) % (1 << size) for base in (5, 7))
    total = 0
    for k in range(rows): total ^= (left >> k & firsts) * ((right >> rows * k) % (1 << rows))
    return total % PRIME


def matrices(rows, result):
    """The lines of the file, for matrices with so many rows and a theorem with this result."""
    text = (HERE / "files/matrix.ndjson").read_text()
    for old, new in ((ROWS, rows), (remainder(ROWS), result)):
        old, new = (f'"natVal":"{n}"' for n in (old, new))
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


class Kernel:
    def __init__(self, cetta, program, directory):
        self.file = Path(directory) / "matrix.ndjson"
        self.command = [str(Path(cetta).resolve()), "--no-results", "--lang", "petta", "tools/check_lean_export.metta", "--budget"]
        self.program = str(Path(program).resolve())

    def run(self, text, budget):
        """The exit status with this budget for each question, and the processor time in seconds."""
        self.file.write_text(text)
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        done = subprocess.run([*self.command, str(budget), self.program, str(self.file)], cwd=ROOT, capture_output=True, text=True)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        if done.returncode not in (0, 1, 2): sys.exit(f"FAIL: exit status {done.returncode}\n{done.stdout[-500:]}{done.stderr[-500:]}")
        return done.returncode, after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime


def main():
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as directory:
        kernel, budget = Kernel(*sys.argv[1:3], directory), 1 << 16
        right = {rows: matrices(rows, remainder(rows)) for rows in SIZES}
        while kernel.run(right[SIZES[0]], budget)[0]:   # the least power of two that is enough for the smallest ones
            budget *= 2
            if budget >> 32: sys.exit(f"FAIL: the product of matrices with {SIZES[0]} rows is not admitted")
        times = []
        for rows in SIZES:
            runs = [kernel.run(right[rows], 2 * budget) for _ in range(RUNS)]
            if any(status for status, _ in runs): sys.exit(f"FAIL: {rows} rows need more than twice the budget for {SIZES[0]}, {budget}")
            times.append(min(time for _, time in runs))
            if not kernel.run(matrices(rows, remainder(rows) ^ 1), 2 * budget)[0]: sys.exit(f"FAIL: a wrong product with {rows} rows")
    good = times[-1] <= 2 * times[0]
    print(f"{'PASS' if good else 'FAIL'}: products of matrices with {', '.join(map(str, SIZES))} rows take "
          f"{', '.join(f'{time:.2f}' for time in times)} s of processor time, each question at most {2 * budget} units")
    return not good


if __name__ == "__main__": sys.exit(main())
