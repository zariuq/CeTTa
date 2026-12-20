#!/usr/bin/env python3
"""Rebuild one prepared worker and exercise the ordinary HE and PeTTa entries."""

import argparse
from itertools import product
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[3]
DEFINITIONS = """\
(= (region:inner $x $y) (+ (* $x $y) (- $x $y)))
(= (region:outer $x $y) (- (+ (region:inner $x $y) (region:inner $y $x)) 7))
(= (region:checked $x $y)
   (if (< $x 0) (region:outer (- 0 $x) $y) (region:outer $x $y)))
"""
REGULAR = DEFINITIONS + """\
!(region:checked 11 7)
!(region:checked -17 9)
!(region:checked 2 300000000)
!(region:checked 20000 20000)
!(region:checked 3 4)
"""
EDIT = DEFINITIONS + """\
!(region:checked 11 7)
!(remove-atom &self
   (= (region:outer $x $y) (- (+ (region:inner $x $y) (region:inner $y $x)) 7)))
!(add-atom &self
   (= (region:outer $x $y) (- (+ (region:inner $x $y) (region:inner $y $x)) 8)))
!(region:checked 11 7)
!(add-atom &self (= (region:inner $x $y) (+ (* $x $y) 1)))
!(region:checked 11 7)
"""
CONTINUATION = DEFINITIONS + """\
!(bind! &region-seen (new-space))
!(let $n (region:checked 11 7) (add-atom &region-seen (seen $n)))
!(get-atoms &region-seen)
"""


def execute(cetta, dialect, source, *, profile=None, worker=None, export=None,
            native="eager", fuel=None):
    env = os.environ.copy()
    for key in ("CETTA_PREPARED_RULEC_WORKER", "CETTA_PREPARED_RULEC_EXPORT"):
        env.pop(key, None)
    if worker:
        env["CETTA_PREPARED_RULEC_WORKER"] = str(worker)
    if export:
        env["CETTA_PREPARED_RULEC_EXPORT"] = str(export)
    env.pop("CETTA_PREPARED_PURE_NATIVE", None)
    if native:
        env["CETTA_PREPARED_PURE_NATIVE"] = native
    env["CETTA_PREPARED_PURE_DEBUG"] = "0" if fuel else "1"
    command = [cetta, "--lang", dialect]
    if profile:
        command.extend(["--profile", profile])
    if fuel:
        command.extend(["--fuel", str(fuel)])
    return subprocess.run([*command, source], cwd=ROOT, env=env,
                          capture_output=True, text=True, check=fuel is None)


def check_body_bounds(work):
    helper = work / "body-bounds"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2",
                    "-Wall", "-Wextra", "-Werror", "-I", ROOT,
                    ROOT / "tests/rulec/prepared/check_body_bounds.c",
                    ROOT / "src/prepared_pure_rulec.c", ROOT / "src/native_sha256.c",
                    "-pthread", "-ldl", "-o", helper], check=True)
    env = os.environ.copy()
    env.pop("CETTA_PREPARED_RULEC_WORKER", None)
    exports = {}
    for kind in ("original", "renamed", "truncated"):
        directory = work / kind
        directory.mkdir()
        subprocess.run([helper, kind], env={**env, "CETTA_PREPARED_RULEC_EXPORT": str(directory)},
                       check=True)
        exports[kind] = sorted(directory.glob("*.tcalc"))
    assert not exports["truncated"], exports["truncated"]
    original, = exports["original"]
    renamed, = exports["renamed"]
    assert original.name == renamed.name
    assert original.read_bytes().split(b"\n", 1)[1] == renamed.read_bytes().split(b"\n", 1)[1]
    print("Explicit body bounds and renumbered register identity passed")


def check(rulec, cetta, work):
    check_body_bounds(work)
    source = work / "prepared.metta"
    source.write_text(REGULAR)
    edit = work / "edit.metta"
    edit.write_text(EDIT)
    continuation = work / "continuation.metta"
    continuation.write_text(CONTINUATION)
    plans = work / "plans"
    plans.mkdir()
    execute(cetta, "petta", source, export=plans)
    paper, = plans.glob("*.tcalc")
    assert "(choice0 1 " in paper.read_text() and "(choice0 0 " in paper.read_text()
    # A worker built from another layout can carry different diagnostic
    # counts with the same typed paper rules.
    layout = work / "different-layout.tcalc"
    layout.write_bytes(b"; prepared scalar region 4096 instructions 64 heads\n"
                       + paper.read_bytes().split(b"\n", 1)[1])
    worker = work / "worker.so"
    subprocess.run([sys.executable, ROOT / "tools/rulec/build_prepared_worker.py",
                    rulec, layout, worker], check=True)

    for dialect, profile in product(("petta", "he"), (None, "extended")):
        reference = execute(cetta, dialect, source, profile=profile, native="0")
        x86 = execute(cetta, dialect, source, profile=profile)
        compiled = execute(cetta, dialect, source, profile=profile, worker=worker, native=None)
        assert reference.stdout == x86.stdout == compiled.stdout
        assert compiled.stderr.count("rulec worker returned") == 3, compiled.stderr
        assert compiled.stderr.count("rulec worker declined") == 2, compiled.stderr
        assert compiled.stderr.count("register code lowered to native code") == 2, compiled.stderr
        disabled = execute(cetta, dialect, source, profile=profile, worker=worker, native="0")
        assert disabled.stdout == reference.stdout
        assert "rulec worker returned" not in disabled.stderr
        assert "reached tail entry" not in disabled.stderr

        reference_edit = execute(cetta, dialect, edit, profile=profile, native="0")
        compiled_edit = execute(cetta, dialect, edit, profile=profile, worker=worker)
        assert reference_edit.stdout == compiled_edit.stdout
        assert compiled_edit.stderr.count("rulec worker returned") == 1, compiled_edit.stderr
        assert "register code lowered to native code" in compiled_edit.stderr, compiled_edit.stderr

        reference_effect = execute(cetta, dialect, continuation, profile=profile, native="0")
        compiled_effect = execute(cetta, dialect, continuation, profile=profile, worker=worker, native=None)
        assert reference_effect.stdout == compiled_effect.stdout
        assert compiled_effect.stdout.count("(seen 147)") == 1
        assert compiled_effect.stderr.count("rulec worker returned") == 1, compiled_effect.stderr

        for fuel in (2, 6, 25):
            reference_cut = execute(cetta, dialect, source, profile=profile, native="0", fuel=fuel)
            compiled_cut = execute(cetta, dialect, source, profile=profile, worker=worker, native=None, fuel=fuel)
            assert (compiled_cut.returncode, compiled_cut.stdout, compiled_cut.stderr) == (
                reference_cut.returncode, reference_cut.stdout, reference_cut.stderr
            )
        print(f"{dialect}/{profile or 'default'} checked guards, overflow, edits, caller effects, and cuts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("rulec", "cetta", "work"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    assert not args.work.exists() or not list(args.work.iterdir()), "use an empty work directory"
    args.work.mkdir(parents=True, exist_ok=True)
    check(args.rulec.resolve(), args.cetta.resolve(), args.work.resolve())
