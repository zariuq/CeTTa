#!/usr/bin/env python3
"""Compare independent source-parser leases on a baked and a bootstrap host."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

from check_lang_library import raw

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from parser_artifact_build_v1 import form, lets, source_descriptor, text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=False)
    fields = source_descriptor(ROOT / "langdef/lang/Datalog.module")
    # Rename one production label without changing its language or action.
    changed = (fields[0].replace('"dl-src:atom"', '"dl-src:Atom"', 1), *fields[1:])
    assert changed != fields and len(changed[0]) == len(fields[0])

    def load(descriptor):
        return form("langdef:load-source-plan", *map(raw, descriptor))

    def parse(handle, source):
        return form("langdef:parse-source-plan", handle, raw(source), "100000", "10")

    source = '.decl Result(x:number)\n.output Result\nResult(1).\n'
    program = ("!(import! &self " + text(ROOT / "lib/lib_module.metta") + ")\n" +
        "(= (accepted (SourceParseV1 0 $ok (SourceValuesV1 $one) $forest)) Accepted)\n" +
        "(= (accepted (SourceParseV1 0 $ok (SourceValuesV1) $forest)) Rejected)\n" +
        "(= (closed-error (Error $call $reason)) Closed)\n!" + lets([
            ("$first", load(fields)), ("$second", load(fields)), ("$other", load(changed)),
            ("$distinct", "(test (== $first $second) false)"),
            ("$first-result", parse("$first", source)),
        ], form("case", "$first-result", form(form("(SourceParseV1 0 $accepted $v $f)", lets([
            ("$closed", "(test (langdef:close-source-plan $first) true)"),
            ("$invalid", "(test (closed-error (langdef:source-plan-forest $f 10000)) Closed)"),
            ("$s", form("test", form("accepted", parse("$second", source)), "Accepted")),
            ("$t", form("test", form("accepted", parse("$other", source)), "Accepted")),
            ("$u", form("test", form("accepted", parse("$second", "@")), "Rejected")),
            ("$close-second", "(test (langdef:close-source-plan $second) true)"),
            ("$close-other", "(test (langdef:close-source-plan $other) true)"),
        ], "(function (return FixedSourcePlanPassed))"))))) + "\n")
    fixture = args.work / "fixed-source-plan.metta"
    fixture.write_text(program, encoding="utf-8")
    for role, binary, routes in [
            ("baked", args.binary, ["restore", "share", "compile"]),
            ("bootstrap", args.bootstrap, ["compile"] * 3)]:
        run = subprocess.run([binary.resolve(), "--lang", "petta", "--profile", "extended",
                              "--run-contract", fixture.resolve()], cwd=ROOT, timeout=60,
                             env={**os.environ, "CETTA_SOURCE_PLAN_TRACE": "1"}, capture_output=True)
        (args.work / (role + ".out")).write_bytes(run.stdout)
        (args.work / (role + ".err")).write_bytes(run.stderr)
        actual = [line.split()[-1].decode() for line in run.stderr.splitlines()
                  if line.startswith(b"[source-plan]")]
        if run.returncode or run.stdout.count("✅".encode()) != 8 or b"FixedSourcePlanPassed" not in run.stdout or actual != routes:
            raise SystemExit(f"{role}: status={run.returncode}, routes={actual}, "
                             f"output={run.stdout[-800:]!r}, diagnostic={run.stderr[-400:]!r}")
    print("Fixed source grammar: same observations, separate leases, edited descriptor recompiled")


if __name__ == "__main__":
    main()
