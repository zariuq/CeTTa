"""Run one experiment per process; an interruption is never a negative."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BIN = Path(os.environ.get("CETTA", ROOT / "cetta")).resolve()
EX = ROOT / "examples/relay/observations"


def run(source, count, seconds=120, *, language="relay", label="", incomplete=False):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / ("read.tcalc" if language == "tcalc" else "read.metta")
        path.write_text(source)
        profile = ["--profile", "extended"] if language == "he" else []
        try:
            child = subprocess.run([BIN, "--quiet", "--lang", language, *profile, path], cwd=work,
                                   text=True, capture_output=True, timeout=seconds)
        except subprocess.TimeoutExpired as e:
            if not incomplete or e.stderr:
                raise
            print(f"{label}: timeout at {seconds}s; no conclusions credited", flush=True)
            return []
        if child.returncode or child.stderr:
            raise RuntimeError((label, child.returncode, child.stderr[:600], child.stdout[-600:]))
        lines = child.stdout.splitlines()
        if len(lines) != count or not all(lines):
            raise ValueError((label, count, len(lines), lines[:3]))
        return lines


def example(name):
    """The example's text for a program elsewhere: what it includes in place,
    what it imports by its full path."""
    src = (EX / (name + ".metta")).read_text()
    for world in EX.glob("*_world.metta"):
        src = src.replace(f'!(include "{world.name}")', world.read_text())
        src = src.replace(f'"{world.name}"', f'"{world}"')
    return src


def exact(label, source, expected, **kw):
    got = run(source, len(expected), label=label, **kw)
    for i, (x, y) in enumerate(zip(got, expected, strict=True), 1):
        if x != y:
            raise ValueError(f"{label} line {i}: expected {y!r}, got {x!r}")
    print(f"{label}: {len(got)} exact results", flush=True)
