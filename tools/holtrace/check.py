#!/usr/bin/env python3
"""Opt-in HOLTrace 1 conversion, native HOLR replay and independent task checking.

Run from a CeTTa source tree with a C11 compiler, C++17, GNU make, nm
and libzstd headers and library. Compressed Fermat input also uses the
zstd command for its independent expanded digest. This does not rebuild the CeTTa executable.
The small suite is local. The Fermat command takes a previously downloaded
fermat-sparse-v1 certificate in .50 or .50.zst format. Neither command
downloads anything. The full run needs temporary space for the HOLR file.

Supported input is the HOLTrace 1 proof fragment specified at
https://holtrace.cr.yp.to/format.html. The adapter reads a/b type declarations,
c/d/e/f term declarations, t claims, / labels, the ten inference rules,
X axioms, C definitions and A/D type definitions. It rejects noncanonical
integers and separators. Optional comma and semicolon records for rebuilding
ProofTrace files are unsupported. The adapter checks definition names,
declared compound term types, representation predicates and type variables.
Its additional type-witness checks are separate from the t annotation count.
It does not preserve ProofTrace IDs. Final mode skips all earlier t equality
checks but still translates the inferences and checks type witnesses.

A trusted task file has one tab-separated row per obligation and a final LF.
Use CeTTa's typed HOL term and type syntax. Terms are compared up to alpha.
GOAL, DEF, TYPE and AX require a closed sequent, a defining body, a subtype
predicate and a permitted axiom respectively. The supported row forms are

    GOAL  label  conclusion
    DEF   name  generic-type  body
    TYPE  name  arity  abs  rep  abs-type  rep-type  predicate
    CONST name  generic-type
    BASIC name  arity
    AX    identifier  formula

The reader requires precisely one named closed goal and the listed axiom
set. It checks the named declarations, while the kernel checks the entire
history. The expected task must be supplied independently of the trace.
For generated examples see small.py and fermat_task.py.
"""

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RELEASE = {
    False: "edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac",
    True: "0855db88317c7b866f121e678625fe30aeecb068cf89a2a91ca0bc1a4fbd576b",
}
FERMAT_TASK = "5d9b99c21919a18a1c281d8aa06ddfbd1984e6af05716ef31932b00017ae4133"


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def require_digest(path, expected):
    value = digest(path)
    if value != expected:
        raise ValueError(f"{path.name} has unexpected SHA-256 {value}")
    print(f"{path.name} SHA-256 {value}", flush=True)


def verify_release(path):
    compressed = path.suffix == ".zst"
    require_digest(path, RELEASE[compressed])
    if not compressed:
        return
    h = hashlib.sha256()
    with subprocess.Popen(["zstd", "-qdc", "--", str(path)], stdout=subprocess.PIPE) as proc:
        for chunk in iter(lambda: proc.stdout.read(1024 * 1024), b""):
            h.update(chunk)
        if proc.wait() or h.hexdigest() != RELEASE[False]:
            raise ValueError("the decompressed certificate does not match the Fermat release")
    print(f"Expanded SHA-256 {h.hexdigest()}", flush=True)


def run():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--root", type=Path, default=HERE.parents[1], help="CeTTa source tree")
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("small", help="run generated positive and negative controls")
    fermat = sub.add_parser("fermat", help="check the independently specified Fermat task")
    custom = sub.add_parser("task", help="check a caller-supplied independent closed task")
    for mode in (fermat, custom):
        mode.add_argument("trace", type=Path)
        mode.add_argument("--claims", choices=["all", "final"], default="all")
        mode.add_argument("--keep-ids", action="store_true", help="retain all identifiers")
    custom.add_argument("--expected", type=Path, required=True, help="trusted task file")
    custom.add_argument("--policy", choices=["standard", "sealed"], default="standard")
    args = ap.parse_args()
    root = args.root.resolve(strict=True)
    if not (root / "native/hol_light/build.mk").is_file():
        ap.error("expected a CeTTa source tree")
    if args.command != "small":
        trace = args.trace.resolve(strict=True)
        if args.command == "fermat":
            verify_release(trace)
        else:
            task = args.expected.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="holtrace-") as directory:
        tmp = Path(directory)
        for subdir in ["tmp", "bin", "cases", "logs", "reference"]:
            (tmp / subdir).mkdir()
        subprocess.run(
            [
                "make",
                "-s",
                "-f",
                str(HERE / "native.mk"),
                "private",
                "OUT=" + str(tmp),
                "TASK_SRC=" + str(HERE),
            ],
            cwd=root,
            check=True,
        )

        def local(*args):
            subprocess.run(args, cwd=tmp, check=True)

        def measured(*cmd):
            output = subprocess.run(cmd, cwd=tmp, stdout=subprocess.PIPE, text=True)
            print(output.stdout, end="", flush=True)
            output.check_returncode()
            return dict(word.split("=", 1) for word in output.stdout.split() if "=" in word)

        if args.command == "small":
            local(sys.executable, "-E", "-B", HERE / "small.py")
            local(sys.executable, "-E", "-B", HERE / "tests.py")
            local(sys.executable, "-E", "-B", HERE / "fermat_task.py")
            require_digest(tmp / "reference/fermat.task", FERMAT_TASK)
            return
        if args.command == "fermat":
            local(sys.executable, "-E", "-B", HERE / "fermat_task.py")
            task = tmp / "reference/fermat.task"
            require_digest(task, FERMAT_TASK)
        policy = getattr(args, "policy", "standard")
        stream = tmp / "converted.holr"
        plan = measured(
            tmp / "bin/convert",
            trace,
            stream,
            args.claims,
            "keep" if args.keep_ids else "drop",
            policy,
        )
        print(f"Converted HOLR bytes {stream.stat().st_size}", flush=True)
        expected = int(plan["claims"]) if args.claims == "all" else 1
        if int(plan["checked"]) != expected:
            raise ValueError("unaccounted claim annotations")
        if args.command == "fermat":
            if [int(plan[k]) for k in ("claims", "inferences", "witnesses")] != [
                52629113,
                52629114,
                25,
            ]:
                raise ValueError("unexpected Fermat workload")
        outcome = measured(tmp / "bin/judge", task, stream, policy, "1048576", "250000")
        if (
            outcome["records"] != plan["records"]
            or int(outcome["expectations"]) != expected + int(plan["witnesses"])
            or outcome["task"] != "accepted"
        ):
            raise ValueError("replay did not check every requested obligation")


if __name__ == "__main__":
    try:
        run()
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as err:
        print(err, file=sys.stderr)
        sys.exit(1)
