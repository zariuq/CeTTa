"""Check both fresh and reused register code in the prepared-call fixture."""
import os
from pathlib import Path
import subprocess
import sys


def run(binary, program, expected):
    result = subprocess.run([binary, "--lang", "petta", "-e", program], text=True,
                            capture_output=True, env=dict(os.environ, CETTA_PREPARED_PURE_DEBUG="1"))
    compiled = result.stderr.count("prepared-pure code: bodies lowered to register code")
    if result.returncode or compiled != expected or "left to the node executor" in result.stderr:
        raise AssertionError((program.splitlines()[-1], expected, compiled, result.stderr[-700:]))
    return result.stdout


def main():
    binary = Path(sys.argv[1]).resolve()
    fixture = Path(__file__).resolve().parents[1] / "petta/prepared_code.metta"
    program = fixture.read_text()
    expected = fixture.with_suffix(".expected").read_text()
    # Queries in this fixture each occupy a line. Keep exactly the
    # declarations in scope when that query was read.
    declarations, answers = [], []
    cold = 0
    for line in program.splitlines(keepends=True):
        if not line.startswith("!"):
            declarations.append(line)
            continue
        # either has two alternatives. In distinct, upto and fits each
        # yield register code while the machine retains the choices.
        head = line[2:].split()[0]
        count = {"either": 0, "distinct": 2}.get(head, 1)
        answers.append(run(binary, "".join(declarations) + line, count))
        cold += count
    if len(answers) != 18 or cold != 18 or "".join(answers) != expected:
        raise AssertionError("independent prepared queries changed")
    # The final only-nil call reuses its preceding compilation.
    if run(binary, program, cold - 1) != expected:
        raise AssertionError("reusing a prepared program changed its answers")
    print("PASS 18 cold lowerings and 17 with reuse, with identical answers")


if __name__ == "__main__":
    main()
