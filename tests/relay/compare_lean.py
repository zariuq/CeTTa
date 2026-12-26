"""Reproduce the external comparisons one at a time, optionally by name."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ARTICLES = {"beta": "beta", "typing": "typing", "equations": "equation", "linked": "linked"}
READERS = ("contract", "conversion", "elimination", "equation_plan", "formation",
           "induction", "kernel", "lifts", "linked_plan", "material", "paired",
           "paths", "receipts", "region", "staging", "constructors")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("comparisons", nargs="*")
    args = parser.parse_args()
    project = args.lean_project.resolve(strict=True)
    binary = args.binary.resolve(strict=True)
    all_names = [*ARTICLES, *READERS]
    names = args.comparisons or all_names
    unknown = set(names) - set(all_names)
    if unknown:
        parser.error(f"unknown comparison(s): {sorted(unknown)}; expected {all_names}")
    checker = project / ".lake/build/bin/relayTheoryCheck"
    if "constructors" in names and not checker.is_file():
        parser.error("build relayTheoryCheck in the Lean project before running constructors")
    for name in names:
        print(f"Comparing {name}", flush=True)
        command = [sys.executable, "-B", HERE / f"check_lean_{name}.py"]
        if name in ARTICLES:
            generator = f"scripts/relay_{ARTICLES[name]}_articles.lean"
            data = subprocess.run(["lake", "env", "lean", "--run", generator],
                                  cwd=project, stdout=subprocess.PIPE, check=True).stdout
            if not data.strip():
                raise RuntimeError(f"No articles from {generator}")
            subprocess.run([*command, "--binary", binary], input=data, check=True)
        else:
            command.extend(["--lean-project", project])
            if name == "constructors":
                command.extend(["--checker", checker])
            if name == "receipts":
                command.extend(["--binary", binary])
            subprocess.run(command, check=True)
            if name == "induction":
                subprocess.run([*command, "--material"], check=True)
    print(f"PASS: {len(names)} Relay comparison drivers")


if __name__ == "__main__":
    main()
