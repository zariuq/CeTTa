"""Reproduce the portable example outside the source and build trees."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from runner import ROOT, EX, BIN


def populate(work):
    (work / "lib").mkdir()
    todo = [EX / "exchange.metta", EX / "exchange_world.metta"]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        target = work / ("lib" if path.parent == ROOT / "lib" else "") / path.name
        shutil.copyfile(path, target)
        for name in re.findall(r'^!\(import! &self ([a-z0-9_]+)\)', path.read_text(), re.M):
            todo.append(ROOT / "lib" / (name + ".metta"))
    return len(seen)

with tempfile.TemporaryDirectory() as parent:
    work = Path(parent)
    local = work / "cetta"
    shutil.copy2(BIN, local)
    n = populate(work)
    result = subprocess.run([local, "--quiet", "--lang", "relay", "exchange.metta"],
                            cwd=work, text=True, capture_output=True, timeout=60, check=True)
    if result.stderr or result.stdout.splitlines() != [
            "[(Checked (InNormal True))]", "[(Checked (InNormal True))]",
            "[(Checked (SomeFinite True))]", "[(Checked (SomeFinite False))]",
            "[(Rejected stale)]", "[(Checked Countermodel)]", "[(Checked Countermodel)]",
            "[(Checked (InModel False))]"]:
        raise ValueError((result.stdout[:300], result.stderr[:300]))
    print(f"isolated imports: {n} source files, 8 exact replies")
