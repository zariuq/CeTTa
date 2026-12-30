"""Independent byte packing and formatting controls for checked functions."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from checked_core import BINARY, ROOT, run

CONTROL = (ROOT / "tests/checked/packed_words.c").read_text()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    work = Path(tempfile.mkdtemp(prefix="checked-libraries-", dir=ROOT / "build"))
    sources = [ROOT / "checked/examples" / (name + ".cesta") for name in ("PackedWords", "FormatBytes")]
    for source in sources:
        run([BINARY, "checked", "header", source, "-o", work / (source.stem + ".h")])
        run([BINARY, "export-c", source, "-o", work / (source.stem + ".c"), "--"])
    harness = work / "control.c"
    harness.write_text(CONTROL)
    for compiler in ("gcc", "clang"):
        for optimization in ("-O0", "-O2"):
            executable = work / (compiler + optimization)
            run([compiler, "-std=c11", optimization, "-Wall", "-Wextra", "-Wpedantic", "-Werror",
                 "-I", work, *[work / (source.stem + ".c") for source in sources], harness, "-o", executable])
            run([executable], cwd=work)
            for fault in ("packing", "format", "metadata"):
                result = run([executable, fault], cwd=work, success=False)
                assert result.returncode == 78, (compiler, optimization, fault, result.returncode)
        executable = work / (compiler + "-authored")
        run([BINARY, "cc", "--cc", compiler, "-std=c11", "-O2", "-Wall", "-Wextra", "-Wpedantic",
             "-Werror", "-I", work, *sources, harness, "-o", executable])
        run([executable], cwd=work)
        print(compiler + ": 18,432 packing cases; 24,576 numeric formats; metadata, guards and authored builds passed", flush=True)
    if args.sanitizers:
        executable = work / "sanitized"
        run(["clang", "-std=c11", "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-I", work, *[work / (source.stem + ".c") for source in sources], harness, "-o", executable])
        run([executable], cwd=work)
        print("packing and formatting ASan/UBSan passed", flush=True)
    summary = {"binary_sha256": hashlib.sha256(BINARY.read_bytes()).hexdigest(), "work": str(work),
               "packing_cases": 18432, "format_cases": 24576, "sanitizers": args.sanitizers}
    (work / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    (ROOT / "build/checked-libraries-summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
