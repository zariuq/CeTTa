"""Typed byte views, affine owners and readable native lowering."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / "build/cesta"


def run(args, cwd=ROOT, success=True):
    result = subprocess.run(list(map(str, args)), cwd=cwd, capture_output=True)
    if (result.returncode == 0) != success:
        raise AssertionError((args, result.returncode, result.stdout.decode(errors="replace"),
                              result.stderr.decode(errors="replace")))
    return result


def module(body, result="unit", params="", effects="", declarations=""):
    return f"""(cesta checked-c/1 (module controls) (failure checked_failure)
      (allocator checked_allocate checked_release)
      {declarations}
      (fn test (params {params}) (returns {result}) (effects {effects}) (body {body})))
"""


MORE = (ROOT / "tests/checked/Extra.cesta").read_text()


RUNTIME = (ROOT / "tests/checked/byte_views.c").read_text()


def refusal_controls(work):
    fixtures = [
        ("exclusive_alias", "(array bytes 8) (borrow one write bytes) (borrow two write bytes) (return)"),
        ("read_then_write", "(array bytes 8) (borrow one read bytes) (put bytes (usize 0) (u8 1)) (return)"),
        ("owner_read_frozen", "(array bytes 8) (borrow one write bytes) (let x usize (len bytes)) (return)"),
        ("drop_borrowed", "(array bytes 8) (borrow one read bytes) (drop bytes) (return)"),
        ("move_borrowed", "(array bytes 8) (borrow one read bytes) (move other bytes) (return)"),
        ("use_after_move", "(array bytes 8) (move other bytes) (put bytes (usize 0) (u8 1)) (return)"),
        ("use_after_end", "(array bytes 8) (borrow one read bytes) (end one) (let x usize (len one)) (return)"),
        ("use_after_drop", "(array bytes 8) (drop bytes) (let x usize (len bytes)) (return)"),
        ("copy_owner", "(array bytes 8) (copy other bytes) (return)"),
        ("copy_unique", "(array bytes 8) (borrow one write bytes) (copy other one) (return)"),
        ("end_parent", "(array bytes 8) (borrow one write bytes) (borrow child read one) (end one) (return)"),
        ("write_reborrowed", "(array bytes 8) (borrow one write bytes) (borrow child read one) (put one (usize 0) (u8 1)) (return)"),
        ("readonly_write", "(array bytes 8) (borrow one read bytes) (put one (usize 0) (u8 1)) (return)"),
        ("branch_owner", "(array bytes 8) (if true (then (drop bytes)) (else)) (return)"),
        ("loop_owner", "(array bytes 8) (while true (body (drop bytes))) (return)"),
        ("break_owner", "(array bytes 8) (while true (body (drop bytes) (break))) (return)"),
        ("uninitialised", "(let value u8 unknown) (return)"),
        ("mutable_only", "(let value u8 (u8 1)) (set value (u8 2)) (return)"),
        ("implicit_narrow", "(let value u8 (as u8 (u64 256))) (return)"),
        ("wrong_store_type", "(array bytes 8) (put bytes (usize 0) (u64 1)) (return)"),
        ("wrong_index_type", "(array bytes 8) (put bytes (u8 0) (u8 1)) (return)"),
        ("missing_effect", "(allocate bytes (usize 1) (then (return)) (else (return)))"),
        ("break_outside", "(break)"),
    ]
    cases = [(name, module(body)) for name, body in fixtures]
    cases += [
        ("escape_array", module("(array bytes 8) (borrow view read bytes) (return view)",
                               result="read from input", params="(input read)")),
        ("wrong_origin", module("(return other)", result="read from input",
                               params="(input read) (other read)")),
        ("owned_cleanup_effect", module("(return)", params="(input own)")),
        ("call_unique_alias", module("(array bytes 8) (call target bytes bytes) (return)",
             declarations="(fn target (params (a write) (b read)) (returns unit) (effects) (body (return)))")),
        ("call_owned_alias", module("(call target input input) (return)", params="(input own)", effects="heap",
             declarations="(fn target (params (a own) (b own)) (returns unit) (effects heap) (body (return)))")),
        ("foreign_effect", module("(call print) (return)", declarations=
             '(foreign print native_print (params) (returns unit) (effects io) (obligation "I/O"))')),
        ("ignored_owner", module("(call maker input) (return)", params="(input own)", effects="heap",
             declarations="(fn maker (params (bytes own)) (returns own) (effects) (body (return bytes)))")),
        ("missing_return", module("(let value u8 (u8 1))", result="u8")),
        ("unreachable", module("(return) (array bytes 1)")),
        ("wrong_from", module("(return)", declarations=
             "(foreign bad native_bad (params (bytes read)) (returns write from bytes) (effects) (obligation \"bad\"))")),
    ]
    for name, text in cases:
        path = work / (name + ".cesta")
        path.write_text(text)
        result = run([BINARY, "checked", "check", path], success=False)
        assert b"error:" in result.stderr and b"| " in result.stderr, result.stderr
    return len(cases)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    work = Path(tempfile.mkdtemp(prefix="checked-core-", dir=ROOT / "build"))
    sources = [ROOT / "checked/examples/ByteViews.cesta", ROOT / "checked/examples/Owners.cesta",
               work / "Extra.cesta"]
    sources[-1].write_text(MORE)
    for name, source in zip(("ByteViews", "Owners", "Extra"), sources):
        run([BINARY, "checked", "check", source])
        run([BINARY, "checked", "header", source, "-o", work / (name + ".h")])
        run([BINARY, "checked", "plan", source, "-o", work / (name + ".plan")])
        run([BINARY, "export-c", source, "-o", work / (name + ".c"), "--"])
        again = run([BINARY, "export-c", source, "--"]).stdout
        assert again == (work / (name + ".c")).read_bytes(), "export changed between identical runs"
        assert b"#line" not in again
    refusals = refusal_controls(work)
    (work / "runtime.c").write_text(RUNTIME)
    builds = []
    for compiler in ("gcc", "clang"):
        for optimization in ("-O0", "-O2"):
            executable = work / (compiler + optimization)
            flags = ["-std=c11", optimization, "-g0", "-Wall", "-Wextra", "-Wpedantic", "-Werror", "-I", work]
            run([compiler, *flags, *[work / (n + ".c") for n in ("ByteViews", "Owners", "Extra")],
                 work / "runtime.c", "-o", executable])
            run([executable], cwd=work)
            for fault in ("bounds", "overflow", "shift", "division", "require"):
                failed = run([executable, fault], cwd=work, success=False)
                assert failed.returncode == 73, (compiler, optimization, fault, failed.returncode)
            builds.append({"compiler": compiler, "optimization": optimization, "native": True})
        hosted = work / (compiler + "-authored")
        run([BINARY, "cc", "--cc", compiler, "-std=c11", "-O2", "-Wall", "-Wextra",
             "-Wpedantic", "-Werror", "-I", work, *sources, work / "runtime.c", "-o", hosted])
        run([hosted], cwd=work)
        print(compiler + ": checked views, moves, borrowed returns, owner cleanup, allocation failure and traps passed", flush=True)
    if args.sanitizers:
        executable = work / "sanitized"
        run(["clang", "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Wpedantic", "-Werror",
             "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-I", work,
             *[work / (n + ".c") for n in ("ByteViews", "Owners", "Extra")],
             work / "runtime.c", "-o", executable])
        run([executable], cwd=work)
        for fault in ("bounds", "overflow", "shift", "division", "require"):
            failed = run([executable, fault], cwd=work, success=False)
            assert failed.returncode == 73, (fault, failed.returncode, failed.stderr)
        print("clang ASan/UBSan: ownership, cleanup, reborrowing, empty views and traps passed", flush=True)
    summary = {"binary_sha256": hashlib.sha256(BINARY.read_bytes()).hexdigest(),
               "refusals": refusals, "builds": builds, "sanitizers": args.sanitizers, "work": str(work)}
    (work / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    (ROOT / "build/checked-core-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("checked core:", refusals, "refusals;", len(builds), "native builds; authored GCC/Clang builds")


if __name__ == "__main__":
    main()
