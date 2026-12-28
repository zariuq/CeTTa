#!/usr/bin/env python3
"""Measure ordered Transform selection including a check on the resulting store.

Run the same input on one or more binaries. Compare only completed trials.
Use --perf for hardware user instruction counters.
"""
import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time


def source(kind, n):
    clause, result = {
        "take": ("(take (job $x))", "$x"),
        "let": ("(, (take (job $x)) (let $y (+ $x 1)))", "$y"),
        "absent": ("(, (take (job $x)) (absent (stop $x)))", "$x"),
        "collect": ("(, (take (job $x)) (collect (tag $z) $xs))", "($x $xs)"),
        "all": ("(, (take (job $x)) (all (read (tag $z))))", "($x $z)"),
    }[kind]
    return f"""!(import! &self (library lib_transform))
!(bind! &src (new-space))
!(bind! &dst (new-space))
!(add-atom &src (tag ok))
(= (fill $i) (if (> $i 0) (let $_ (add-atom &src (job $i)) (fill (- $i 1))) ready))
(= (run $i) (if (> $i 0)
     (let $_ (transform &src (once {clause}) (done {result}) &dst)
       (run (- $i 1))) finished))
!(fill {n})
!(run {n})
!(length (collapse (match &src (job $x) $x)))
!(length (collapse (match &dst (done $x) $x)))
!(once (match &dst (done $x) $x))
"""


def measure(binary, path, limit, counter):
    env = {k: v for k, v in os.environ.items() if not k.startswith("CETTA_")}
    cmd = [binary, "--lang", "petta", path]
    if counter:
        env["LC_ALL"] = "C"
        cmd = ["perf", "stat", "-x,", "-e", "instructions:u,cycles:u", "-o", counter, "--", *cmd]
    start = time.perf_counter()
    trial = subprocess.run(cmd, capture_output=True, env=env, text=True, check=True, timeout=limit)
    elapsed = time.perf_counter() - start
    if trial.stderr:
        raise RuntimeError(trial.stderr)
    record = {"seconds": elapsed}
    if counter:
        for row in csv.reader(counter.read_text().splitlines()):
            if len(row) >= 3 and row[2] in ("instructions:u", "cycles:u"):
                record[row[2]] = int(row[0])
        if not {"instructions:u", "cycles:u"} <= record.keys():
            raise RuntimeError("The performance counters were unavailable")
    return trial.stdout, record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--size", type=int, default=1000)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--perf", action="store_true")
    parser.add_argument("--timeout", type=float)
    args = parser.parse_args()
    if args.size <= 0 or args.repeat <= 0:
        parser.error("size and repeat must be positive")
    binaries = [(b.resolve(), sha256(b.read_bytes()).hexdigest()) for b in args.binaries]
    with TemporaryDirectory() as work:
        for kind in ("take", "let", "absent", "collect", "all"):
            n = args.size
            path = Path(work) / (kind + ".metta")
            path.write_text(source(kind, n))
            sample = {"let": str(n + 1), "collect": f"({n} ((tag ok)))",
                      "all": f"({n} ok)"}.get(kind, str(n))
            for i in range(args.repeat):
                for binary, identity in binaries[::1 if i % 2 == 0 else -1]:
                    out, record = measure(binary, path, args.timeout, Path(work) / "stat" if args.perf else None)
                    if out.splitlines()[-5:] != ["ready", "finished", "0", str(n), sample]:
                        raise AssertionError((kind, identity, out[-250:]))
                    print(json.dumps({"case": kind, "size": n, "trial": i + 1, "binary": identity,
                                      "input": sha256(path.read_bytes()).hexdigest(), **record}), flush=True)


if __name__ == "__main__":
    main()
