"""End-to-end process measurements, with optional hardware counters."""
import csv
from hashlib import sha256
import os
import subprocess
import time


def digest(path):
    with open(path, "rb") as f:
        h = sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
        return h.hexdigest()


def measure(command, work, args, data=None):
    counters = work / "perf"
    usage = work / "usage"
    env = {k: v for k, v in os.environ.items() if not k.startswith("CETTA_")}
    env["LC_ALL"] = "C"
    cmd = ["/usr/bin/time", "-f", "%e %U %S %M", "-o", usage, "--", *command]
    if args.perf:
        cmd = ["perf", "stat", "-x,", "-e", "instructions:u,cycles:u", "-o", counters, "--", *cmd]
    t = time.perf_counter()
    trial = subprocess.run(cmd, stdin=data, capture_output=True, env=env, text=True,
                           check=True, timeout=args.timeout)
    seconds = time.perf_counter() - t
    if trial.stderr:
        raise RuntimeError(trial.stderr)
    _, user, kernel, rss = usage.read_text().split()
    record = {"seconds": seconds, "user": float(user), "system": float(kernel),
              "peak_kib": int(rss)}
    if args.perf:
        for row in csv.reader(counters.read_text().splitlines()):
            if len(row) >= 3 and row[2] in ("instructions:u", "cycles:u"):
                record[row[2]] = int(row[0])
        if not {"instructions:u", "cycles:u"} <= record.keys():
            raise RuntimeError("The performance counters were unavailable")
    return trial.stdout.splitlines(), record
