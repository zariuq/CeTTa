#!/usr/bin/env python3
"""Compare in-memory declarations with the text reader and the reference kernel.

The files deliberately present some incorrect declarations, catching the
expected exceptions inside Lean. A zero exit alone would miss a disagreement
when the reference kernel catches a bad proposal.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPORT = re.compile(
    r"kernel: asked (\d+), accepted (\d+), refused (\d+), undecided (\d+), "
    r"unsafe or open (\d+), only this one refuses (\d+), only Lean's refuses (\d+), "
    r"Lean's gave up (\d+), documents (\d+), names renamed (\d+)"
)
REFUSALS = {
    "ReaderValues": 8,
    "ReaderLevels": 3,
    "ReaderSharing": 1,
    "ReaderNamespace": 0,
    "ReaderImport": 0,
    "ReaderIdentity": 2,
    "ReaderFresh": 0,
}


def environment(toolchain):
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("LEAN_", "LAKE_", "ELAN_", "CETTA_KERNEL_"))}
    env["PATH"] = str(toolchain / "bin") + os.pathsep + env["PATH"]
    env["CETTA_KERNEL_REPORT"] = "1"
    env["CETTA_KERNEL_RECORD"] = ""
    return env


def check(toolchain, source, refusals, compare, *, build=False, hidden=False):
    env = environment(toolchain)
    if compare:
        env.update(CETTA_KERNEL_REFEREE="1", CETTA_KERNEL_COMPARE="1")
    args = [toolchain / "bin/lean"]
    output = source.with_suffix(".olean")
    if build:
        env["LEAN_PATH"] = str(source.parent)
        if output.exists():
            raise ValueError(f"{source.name} already has an output")
        args += ["-o", output.name]
    proc = subprocess.run([*args, source.name], env=env, cwd=source.parent,
                          stdin=subprocess.DEVNULL, capture_output=True, text=True)
    text = proc.stdout + proc.stderr
    matches = REPORT.findall(text)
    if (proc.returncode != int(hidden) or len(matches) != 1 or "DISAGREEMENT" in text
            or "PANIC" in text or "declaration uses" in text or (build and output.is_file() == hidden)):
        raise SystemExit(f"FAIL {source.name}\n{text}")
    asked, yes, no, left, _, only_objects, only_stock, limit, documents, _ = map(int, matches[0])
    if (no != refusals or (not hidden and not (yes and documents)) or asked != yes + no
            or left or only_objects or only_stock or limit):
        raise SystemExit(f"FAIL {source.name}, expected {refusals} refusals\n{text}")
    if hidden:
        if "Unknown identifier" not in text or "Computation.stored" not in text:
            raise SystemExit(f"FAIL {source.name}, expected a private import diagnostic\n{text}")
        print(f"{source.stem}  unavailable name, no publication", flush=True)
        return
    print(f"{source.stem}  {yes} accepted  {no} refused  {documents} documents", flush=True)


def check_imports(toolchain, compare):
    """Reconstructing a private dependency must not export it to a client."""
    data = [
        ("Stored", "public def Computation.stored : Nat := 7", False),
        ("Facade", "import Stored\npublic def Service.answer : Nat := Computation.stored", False),
        ("Read", "import Facade\npublic def observed := Service.answer", False),
        ("Unavailable", "import Facade\npublic def observed := Computation.stored", True),
        ("Exposed", "import Stored\n@[expose] public def Service.answer : Nat := Computation.stored", True),
        ("Reexport", "public import Stored\n@[expose] public def Service.answer : Nat := Computation.stored", False),
    ]
    with tempfile.TemporaryDirectory() as folder:
        for module, text, hidden in data:
            source = Path(folder).resolve() / (module + ".lean")
            source.write_text("module\n" + text + "\n")
            check(toolchain, source, 0, compare, build=True, hidden=hidden)
    return len(data)


def check_private_edit(toolchain, root):
    """Keep the theorem and public interface fixed while a private dependency changes."""
    env = environment(toolchain)
    env["LEAN_PATH"] = str(root)
    record = str(root / "checked")
    (root / "Seal.lean").write_text(
        "module\nimport all Basis\n"
        "public def Revision.observed : Bool := Revision.hidden\n"
        "public theorem Revision.promised : Revision.observed = true := by rfl\n")
    (root / "User.lean").write_text(
        "module\npublic import Seal\n"
        "public theorem relied : Revision.observed = true := Revision.promised\n")

    def run(name, *, save=False, reuse=False, stale=False):
        opts = ["-o", name + ".olean"] if save else []
        proc = subprocess.run([toolchain / "bin/lean", *opts, name + ".lean"], cwd=root,
                              env=dict(env, CETTA_KERNEL_RECORD=record if reuse else ""),
                              stdin=subprocess.DEVNULL, capture_output=True, text=True)
        text = proc.stdout + proc.stderr
        totals = REPORT.findall(text)
        library = re.findall(r"library checked (\d+), from the record (\d+), malformed (\d+)", text)
        if (proc.returncode != int(stale) or len(totals) != 1 or len(library) != 1
                or "PANIC" in text or "declaration uses" in text):
            raise SystemExit(f"FAIL {name} with private dependency\n{text}")
        asked, yes, no, left, _, ours, other, limit, _, _ = map(int, totals[0])
        checked, reused, malformed = map(int, library[0])
        # Only CeTTa checks the proof stored in Seal when the client imports it.
        if (not asked or asked != yes + no or no != int(stale) or ours != int(stale)
                or other or left or limit or malformed
                or (stale and "in Revision.promised" not in text)):
            raise SystemExit(f"FAIL {name}, wrong verdict for private dependency\n{text}")
        return checked, reused

    def basis(value):
        (root / "Basis.lean").write_text(f"module\npublic def Revision.hidden : Bool := {value}\n")
        run("Basis", save=True)
        return [(root / ("Basis.olean" + ext)).read_bytes() for ext in ("", ".private")]

    public, private = basis("true")
    run("Seal", save=True)
    first, prior = run("User", reuse=True)
    fresh, used = run("User", reuse=True)
    if not first or prior or fresh or not used:
        raise SystemExit(f"FAIL expected cold and warm checks, got {(first, prior)} and {(fresh, used)}")
    unchanged, changed = basis("false")
    if unchanged != public or changed == private:
        raise SystemExit("FAIL expected only the body to change behind the same interface")
    run("User", reuse=True, stale=True)
    run("User", stale=True)
    basis("true")
    run("User", reuse=True)
    print("Private edit  reused original  refused stale proof twice  accepted restoration", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("toolchain", type=Path)
    parser.add_argument("--production", action="store_true", help="use only the ordinary handover")
    args = parser.parse_args()
    toolchain = args.toolchain.resolve()
    for name, count in REFUSALS.items():
        check(toolchain, HERE / (name + ".lean"), count, not args.production)
    # A user may introduce the same spelling before or after a fresh name is chosen.
    with tempfile.TemporaryDirectory() as folder:
        text = (HERE / "ReaderFresh.lean").read_text()
        move, after = "  give other 0\n", "  give `item 2\n"
        if text.count(move) != 1 or text.count(after) != 1:
            raise ValueError("the two declaration sites are missing")
        path = Path(folder) / "ReaderLate.lean"
        path.write_text(text.replace(move, "").replace(after, after + move))
        check(toolchain, path, 0, not args.production)
    count = check_imports(toolchain, not args.production)
    with tempfile.TemporaryDirectory() as folder:
        check_private_edit(toolchain, Path(folder).resolve())
    print(f"PASS: {len(REFUSALS) + 1 + count} Lean source files and a three-module revision")


if __name__ == "__main__":
    main()
