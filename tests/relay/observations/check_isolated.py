"""Reproduce two portable examples outside the source and build trees."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from runner import ROOT, EX, HERE, BIN

FILES = {name: files.split() for name, files in re.findall(
    r"^\(module (\S+) ([^()]*)", (ROOT / "lib/relay/modules.metta").read_text(), re.M)}


def populate(work):
    (work / "lib/relay").mkdir(parents=True)
    shutil.copyfile(ROOT / "lib/relay/modules.metta", work / "lib/relay/modules.metta")
    todo = [EX / "exchange.metta", EX / "exchange_world.metta", EX / "gaps.metta"]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        target = work / ("lib" if path.parent == ROOT / "lib" else "") / path.name
        shutil.copyfile(path, target)
        for name in re.findall(r'^!\(import(?:-as)?! &self ([a-z0-9_-]+)[ )]', path.read_text(), re.M):
            todo += [ROOT / "lib" / (file + ".metta") for file in FILES.get(name, [name])]
    return len(seen)

with tempfile.TemporaryDirectory() as parent:
    work = Path(parent)
    local = work / "cetta"
    shutil.copy2(BIN, local)
    n = populate(work)
    expected = {
        "exchange": [
            "[(Checked (InNormal True))]", "[(Checked (InNormal True))]",
            "[(Checked (SomeFinite True))]", "[(Checked (SomeFinite False))]",
            "[(Rejected stale)]", "[(Checked Countermodel)]", "[(Checked Countermodel)]",
            "[(Checked (InModel False))]", "[(Checked (SomeFinite False))]"],
        "gaps": (HERE / "gaps.out").read_text().splitlines()}
    for name, lines in expected.items():
        result = subprocess.run([local, "--quiet", "--lang", "relay", name + ".metta"],
                                cwd=work, text=True, capture_output=True, timeout=60, check=True)
        if result.stderr or result.stdout.splitlines() != lines:
            raise ValueError((name, result.stdout[:300], result.stderr[:300]))
    print(f"isolated imports: {n} source files, {sum(map(len, expected.values()))} exact replies")
