"""Run the computed Lean checker built by the same make rules as the CLI."""
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from guest_derivations import forms


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


GRAMMAR = {"transform": ".reader", "parser": ".parser", "json": None}


def prepare(binary, directory, reader="transform"):
    program = directory / "lean.tcalc"
    grammar = [program.with_suffix(GRAMMAR[reader])] if GRAMMAR[reader] else []
    subprocess.run(["make", "-s", "-f", "mk/proof_checkers.mk", f"BIN={binary}",
                    f"PROOF_CHECKER_DIR={directory}", program, *grammar],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    return program


def command(binary, program, path, budget, reader="transform", *, policy=None,
            portable_core=False, compact_input=False):
    options = [] if policy is None else ["--policy", policy]
    if portable_core:
        options.append("--portable-core")
    if compact_input:
        options.append("--compact-input")
    return [binary, "--no-results", "--lang", "petta", "tools/check_lean_export.metta",
            "--reader", reader, "--budget", str(budget), *options, program, path]


@dataclass(frozen=True)
class Result:
    status: str
    declarations: int
    line: int | None
    reason: str
    asked: int
    computed: int
    axioms: tuple
    aside: tuple


def result(code, stdout, stderr):
    """A process exit alone cannot establish a decision."""
    if code not in (0, 1, 2):
        raise ValueError((code, stdout[-150:], stderr[-150:]))
    [record] = forms(stdout.decode())
    tag, verdict, asked, computed, axioms, aside = record
    fields = (asked, computed, axioms, aside)
    require(tag == "Checked" and isinstance(verdict, tuple)
            and all(isinstance(x, tuple) and len(x) == 2 for x in fields)
            and tuple(x[0] for x in fields) == ("asked", "computed", "axioms", "aside")
            and isinstance(axioms[1], tuple) and isinstance(aside[1], tuple), record)
    label, n, *details = verdict
    declined = label == "Declined"
    require(label in (("Stated",), ("Refused",), ("Undecided", "Declined"))[code] and
            len(details) == (2 if code else 0), verdict)
    line, reason = None, ""
    if details:
        line = int(details[0])
        why = details[1]
        require(bool(why), verdict)
        reason = why[0] if isinstance(why, tuple) else why
        if declined:
            require(isinstance(why, tuple) and len(why) == 2 and reason == "AxiomPolicy", verdict)
    status = "declined" if declined else ("accepted", "refused", "undecided")[code]
    return Result(status, int(n), line, reason,
                  int(asked[1]), int(computed[1]), axioms[1], aside[1])


class Reader:
    def __init__(self, binary, directory, *, reader="transform"):
        self.binary = binary
        self.reader = reader
        self.program = prepare(binary, directory, reader)

    def check_file(self, path, *, timeout, work, policy=None,
                   portable_core=False, compact_input=False):
        p = subprocess.run(command(self.binary, self.program, path, work, self.reader, policy=policy,
                                   portable_core=portable_core, compact_input=compact_input),
                           cwd=ROOT, capture_output=True, timeout=timeout)
        return result(p.returncode, p.stdout, p.stderr)
