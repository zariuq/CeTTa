"""Time module reading, plan emission and native registration compilation."""

import argparse
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--rulec", type=Path, required=True)
    parser.add_argument("--cc", required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    package = root / "native/tcalc/reference"
    with tempfile.TemporaryDirectory(prefix="lean-plan-") as directory:
        output = Path(directory)/"program.c"
        started = time.perf_counter()
        subprocess.run([sys.executable, root/"tools/rulec/regen_lean_module.py", args.cetta,
                        args.rulec, package/"lean_rules/LeanKernel.module", package/"TcalcCatalogue.module",
                        output], cwd=root, check=True)
        generated = time.perf_counter()
        if output.read_bytes() != (root/"native/lean/generated/lean_kernel_program.c").read_bytes():
            raise SystemExit("regenerated executable plan differs from the shipped plan")
        subprocess.run([*shlex.split(args.cc), "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror",
                        "-Inative/tcalc", "-c", output, "-o", output.with_suffix(".o")], cwd=root, check=True)
        print(json.dumps(dict(emit_seconds=generated-started, compile_seconds=time.perf_counter()-generated,
                              source_bytes=output.stat().st_size, object_bytes=output.with_suffix(".o").stat().st_size)))


if __name__ == "__main__":
    main()
