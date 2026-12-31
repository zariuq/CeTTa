"""Run the computed Lean checker built by the same make rules as the CLI."""
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from guest_derivations import forms


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


GRAMMAR = {"transform": ".reader", "parser": ".parser", "json": None}


def grammar_file(program, reader):
    """What reads the lines stands beside the program and has its name alone."""
    return program.with_name(program.name.removesuffix(".inferences.tcalc") + GRAMMAR[reader])


def prepare(binary, directory, reader="transform"):
    program = directory / "lean.inferences.tcalc"
    grammar = [grammar_file(program, reader)] if GRAMMAR[reader] else []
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


STANDARD_AXIOMS = frozenset({'"propext"', '"Classical.choice"', '"Quot.sound"'})


def enforce_policy(obs, policy="sealed"):
    """Enforce strict client-side axiom and aside policy on a checker verdict."""
    require(policy in ("sealed", "standard", "open"), f"unknown policy {policy!r}")
    if obs.status != "accepted":
        return False, f"{obs.status}:{obs.reason}"
    if obs.aside:
        return False, f"aside:{obs.aside}"
    if policy == "sealed" and obs.axioms:
        return False, f"extra-axioms:{obs.axioms}"
    if policy == "standard":
        extra = tuple(a for a in obs.axioms if a not in STANDARD_AXIOMS)
        if extra:
            return False, f"extra-axioms:{extra}"
    return True, "accepted"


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
    require(label in (("Stated",), ("Invalid",), ("Undecided", "Declined"))[code] and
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
    def __init__(self, binary, directory, program=None, *, reader="transform"):
        self.binary = Path(binary).resolve(strict=True)
        self.work = Path(directory)
        self.reader = reader
        self.program = Path(program).resolve(strict=True) if program else prepare(self.binary, self.work, reader)

    def check_file(self, path, *, timeout=120, work=10**12, program=None, policy=None,
                   portable_core=False, compact_input=False):
        p = subprocess.run(command(self.binary, program or self.program, path, work, self.reader, policy=policy,
                                   portable_core=portable_core, compact_input=compact_input),
                           cwd=ROOT, capture_output=True, timeout=timeout)
        return result(p.returncode, p.stdout, p.stderr)

    def read(self, data, *, timeout=120, work=10**12, program=None, policy=None):
        with tempfile.NamedTemporaryFile(dir=self.work, suffix=".ndjson", delete=False) as f:
            f.write(data)
            path = Path(f.name)
        try:
            return self.check_file(path, timeout=timeout, work=work, program=program, policy=policy)
        finally:
            path.unlink(missing_ok=True)

    def omit(self, needle, *, label="omitted"):
        text = self.program.read_text()
        lines = text.splitlines(keepends=True)
        kept = [line for line in lines if not line.startswith(needle)]
        require(len(kept) < len(lines), f"no line starting with {needle!r}")
        out = self.work / f"{label}.inferences.tcalc"
        out.write_text("".join(kept))
        return out
