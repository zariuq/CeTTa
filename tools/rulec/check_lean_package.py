"""Verify the source and generated files shipped with the Lean module."""

import hashlib
import json
from pathlib import Path
import sys


def check(root, files):
    for name, expected in files.items():
        path = root / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Lean package digest differs for {path}")


if __name__ == "__main__":
    package = Path(sys.argv[1])
    manifest = json.loads((package / "SOURCE.json").read_text())
    check(package, manifest["files"])
    check(Path(__file__).resolve().parents[2], manifest["generated"])
