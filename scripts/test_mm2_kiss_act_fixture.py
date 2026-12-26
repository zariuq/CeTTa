#!/usr/bin/env python3
"""Run an MM2 program on an ACT file that another process has written."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--writer",
        type=Path,
        default=ROOT / "tests/support/prepare_mm2_kiss_fruit_colors_act.metta",
        help="MeTTa program that writes the file, named relative to the program",
    )
    parser.add_argument(
        "--program", type=Path, default=ROOT / "tests/mm2_kiss_act_join.mm2"
    )
    parser.add_argument("command", nargs="+", help="CeTTa with its options, after --")
    options = parser.parse_args()

    runtime = ROOT / "runtime"
    runtime.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="mm2-act-", dir=runtime) as directory:
        writer = shutil.copy(options.writer, directory)
        written = subprocess.run(
            [*options.command, "--quiet", "--profile", "extended", "--lang", "he", writer],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
        if written.returncode or written.stdout or not list(Path(directory).glob("*.act")):
            raise RuntimeError(f"no ACT file was written: {written.stdout}")
        return subprocess.run(
            [*options.command, "--lang", "mm2", str(options.program)],
            env=os.environ | {"MORK_ACT_PATH": directory},
            stderr=subprocess.STDOUT,
            check=False,
        ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
