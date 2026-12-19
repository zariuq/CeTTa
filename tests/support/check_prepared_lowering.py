"""Run each query of the prepared-call fixture on its own, so that none can lean on an earlier one."""
from pathlib import Path
import subprocess
import sys


def main():
    binary = Path(sys.argv[1]).resolve()
    fixture = Path(__file__).resolve().parents[1] / "petta/prepared_code.metta"
    # Queries in this fixture each occupy a line. Keep exactly the
    # declarations in scope when that query was read.
    declarations, answers = [], []
    for line in fixture.read_text().splitlines(keepends=True):
        if not line.startswith("!"):
            declarations.append(line)
            continue
        result = subprocess.run([binary, "--lang", "petta", "-e", "".join(declarations) + line],
                                text=True, capture_output=True)
        if result.returncode:
            raise AssertionError((line, result.stderr[-700:]))
        answers.append(result.stdout)
    if "".join(answers) != fixture.with_suffix(".expected").read_text():
        raise AssertionError("a query alone answers otherwise than in the file")
    print(f"PASS: {len(answers)} queries answer alone as they do in one file")


if __name__ == "__main__":
    main()
