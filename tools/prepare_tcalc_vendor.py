#!/usr/bin/env python3
"""Prepare a reviewable Transform source snapshot in a new directory."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
PIN = Path("native/tcalc/vendor.sha256")

# Keep the existing CeTTa vocabulary edit confined to a comment.
COMMENTS = {
    "reference/tcalc_engine.c": (rb"/\* A [a-z]+ expression: a token,", b"/* A parsed expression: a token,"),
}


# CeTTa's solver is native/tcalc/tcalc_solver.c. The files that upstream compiles with its own solver
# find the headers of this one.
def with_solver(local, data):
    if local.parts[0] != "reference":
        return data
    above = b"../" * (len(local.parts) - 1)
    data = re.sub(rb'#include "(?:\.\./)*tcalc_ref(\w*)\.h"', rb'#include "' + above + rb'tcalc_solver\1.h"', data)
    return data.replace(b"tcalc_ref", b"tcalc_solver")


def prepare(source, destination, revision, working):
    def git(*args):
        return subprocess.check_output(["git", "-C", source, *args])

    commit = git("rev-parse", "--verify", revision + "^{commit}").decode().strip()
    if working and commit != git("rev-parse", "HEAD").decode().strip():
        raise ValueError("--working-tree requires HEAD")
    destination.mkdir(parents=True, exist_ok=False)
    files = []
    for line in (ROOT / PIN).read_text().splitlines():
        _, name = line.split("  ", 1)
        local = Path(name).relative_to(PIN.parent)
        if ".." in local.parts or local.parts[0] not in {"guests", "reference"}:
            raise ValueError(f"unexpected vendor path {name}")
        upstream = local.as_posix().removeprefix("guests/")
        if upstream == "reference/LICENSE":
            upstream = "LICENSE"
        if working:
            origin = source / upstream
            if origin.is_symlink() or not origin.is_file():
                raise ValueError(f"expected regular file {upstream}")
            data = origin.read_bytes()
        else:
            data = git("show", f"{commit}:{upstream}")
        if upstream in COMMENTS:
            data = re.sub(*COMMENTS[upstream], data, count=1)
        data = with_solver(local, data)
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        files.append(f"{sha256(data).hexdigest()}  {name}\n")
    (destination / PIN).write_text("".join(files))
    print(commit, "working-tree" if working else "commit", len(files), "files")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="tcalc repository")
    parser.add_argument("destination", type=Path, help="new directory outside the CeTTa source tree")
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--working-tree", action="store_true", help="explicitly include uncommitted inputs")
    args = parser.parse_args()
    if args.destination.resolve().is_relative_to(ROOT):
        parser.error("prepare the candidate outside the CeTTa source tree")
    prepare(args.source, args.destination, args.revision, args.working_tree)
