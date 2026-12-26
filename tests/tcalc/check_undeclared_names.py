#!/usr/bin/env python3
"""Read inferences without declarations. undeclared_names.metta compares them with inferences that declare all their names,
and takes the declarations of other modules away to find them again. Its answers are in undeclared_names.expected."""

import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    options.work.mkdir(parents=True, exist_ok=True)
    result = subprocess.run([options.cetta.resolve(), "--no-results", HERE / "undeclared_names.metta"],
                            cwd=HERE.parents[1], capture_output=True, text=True)
    (options.work / "undeclared_names.out").write_text(result.stdout)
    said, wanted = result.stdout.splitlines(), (HERE / "undeclared_names.expected").read_text().splitlines()
    assert result.returncode == 0 and said == wanted, (
        [pair for pair in zip(said, wanted) if pair[0] != pair[1]][:3], len(said), len(wanted), result.stderr[-400:])
    print(f"undeclared_names.metta: {len(wanted)} lines as expected.")


if __name__ == "__main__":
    main()
