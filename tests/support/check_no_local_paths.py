#!/usr/bin/env python3
"""No tracked file names a local absolute path.

Build and test scripts find what they need relative to the checkout, from a
sibling checkout in the same directory (MORK, PathMap, PeTTa, ...), from PATH,
or from a variable the caller sets; records name files relative to the root
they came from.  So a path into a home directory, into a shared directory of
this machine or into an agent's scratch directory never belongs in a tracked
file.  Vendored upstream sources (ext/) are their authors' and are not read.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = "tests/support/check_no_local_paths.py"
LOCAL = re.compile(
    rb"(?<![\w./~-])(?:/home/[a-z_][a-z0-9_-]*/|/Users/[A-Za-z]|/root/"
    rb"|/shared/[a-z]|/tmp/claude)")


def main():
    try:
        listed = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, check=True,
                                capture_output=True).stdout
    except (OSError, subprocess.CalledProcessError):
        print("SKIP: test-no-local-paths (not a git checkout)")
        return 0
    found = []
    for name in listed.split(b"\0"):
        path = name.decode(errors="replace")
        if not path or path.startswith("ext/") or path == SELF:
            continue
        file = ROOT / path
        if file.is_symlink() or not file.is_file():
            continue
        data = file.read_bytes()
        match = LOCAL.search(data)
        if match:
            line = data.count(b"\n", 0, match.start()) + 1
            found.append(f"{path}:{line}: {match.group().decode(errors='replace')}")
    if found:
        print("FAIL: tracked files name local absolute paths:")
        print("\n".join(found))
        return 1
    print("PASS: no tracked file names a local absolute path")
    return 0


if __name__ == "__main__":
    sys.exit(main())
