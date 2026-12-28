#!/usr/bin/env python3
"""Compare PeTTa clients of the shared Transform term table.

Run from the CeTTa checkout. Every measurement checks successful and
refused queries. Use --perf on platforms providing perf stat.
"""

import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time


HERE = Path(__file__).resolve().parent
CASES = {"retain.metta": "(Checked 32000 120)",
         "apply.metta": "(Checked 300 300)", "distinct.metta": "(Checked 4096)"}
STATS = re.compile(r"\(TransformPool live=(\d+) bytes=(\d+) collections=(\d+)\)")


def run(binary, name, compact, force, counters):
    env = dict(os.environ, CETTA_TCALC_POOL_STATS="1")
    env.pop("CETTA_TCALC_INDEX", None)
    env.pop("CETTA_TCALC_SESSION_ROOM", None)
    if compact:
        env["CETTA_TCALC_INDEX"] = "bucket10"
    if force:
        env["CETTA_TCALC_SESSION_ROOM"] = "0"
    command = [binary, "--no-results", "--lang", "petta", HERE / name]
    data = {"case": name, "index": "bucket10" if compact else "ordinary",
            "collection": "forced" if force else "default"}
    with TemporaryDirectory() as tmp:
        report = Path(tmp) / "counts"
        if counters:
            env["LC_ALL"] = "C"
            command = ["perf", "stat", "-x,", "-e", "instructions:u,cycles:u",
                       "-o", report, "--", *command]
        then = time.perf_counter()
        proc = subprocess.run(command, env=env, capture_output=True, text=True)
        data["elapsed_s"] = round(time.perf_counter() - then, 6)
        match = STATS.fullmatch(proc.stderr.strip())
        if proc.returncode or proc.stdout.splitlines() != [CASES[name]] or not match:
            raise RuntimeError((name, proc.returncode, proc.stdout[-200:], proc.stderr[-200:]))
        data.update(zip(("live", "bytes", "collections"), map(int, match.groups())))
        if force and not data["collections"]:
            raise RuntimeError(f"No forced collection in {name}")
        if counters:
            for row in csv.reader(report.read_text().splitlines()):
                if len(row) >= 3 and row[2] in ("instructions:u", "cycles:u"):
                    data[row[2]] = int(row[0])
            if not {"instructions:u", "cycles:u"} <= data.keys():
                raise RuntimeError("Missing performance counters")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--perf", action="store_true")
    parser.add_argument("--repeat", type=int, default=1)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    binaries = [(b.resolve(strict=True), sha256(b.read_bytes()).hexdigest()) for b in args.binaries]
    for rep in range(args.repeat):
        for name in CASES:
            for compact in (False, True):
                for force in (False, True):
                    for binary, identity in (binaries[::-1] if rep % 2 else binaries):
                        row = run(binary, name, compact, force, args.perf)
                        if sha256(binary.read_bytes()).hexdigest() != identity:
                            raise RuntimeError("Binary changed during measurement")
                        print(json.dumps(dict(row, repeat=rep, binary=identity)), flush=True)


if __name__ == "__main__":
    main()
