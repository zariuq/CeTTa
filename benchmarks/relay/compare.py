#!/usr/bin/env python3
"""Measure the same Relay sources on distinct builds, checking every execution."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import statistics
import subprocess
import tempfile

import applications


def compare(case, binaries, repeats):
    code = applications.program(case).encode()
    expected = Counter(case["expected"])
    runs = {b: [] for b in binaries}
    with tempfile.NamedTemporaryFile(suffix=".metta") as file:
        file.write(code)
        file.flush()
        for i in range(repeats):
            for binary in binaries[::1 if i % 2 == 0 else -1]:
                cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--",
                       "/usr/bin/time", "-f", "peak=%M", str(binary),
                       "--lang", "relay", file.name]
                run = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=True)
                actual = applications.observe(case, run.stdout.splitlines())
                if actual != expected:
                    raise AssertionError((case["case"], binary.name, "incorrect answers"))
                lines = run.stderr.splitlines()
                peak = next(int(line[5:]) for line in lines if line.startswith("peak="))
                cost = next(int(line.split(",")[0]) for line in lines if ",instructions:u," in line)
                runs[binary].append((cost, peak))
    for binary, samples in runs.items():
        print(case["case"], binary.name, *(statistics.median(c) for c in zip(*samples)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    binaries = [p.resolve() for p in opts.binaries]
    for binary in binaries:
        print(binary.name, hashlib.sha256(binary.read_bytes()).hexdigest())
    print("workload binary instructions peak_KiB")
    app = applications.app
    for case in app.counter_cases("measure"):
        if case["case"] == "counter_64_natural":
            compare(case, binaries, opts.repeat)
    compare(next(app.tally_cases("smoke")), binaries, opts.repeat)
    compare(next(app.tally_cases("measure")), binaries, opts.repeat)


if __name__ == "__main__":
    main()
