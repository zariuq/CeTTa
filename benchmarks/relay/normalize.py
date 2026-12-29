"""Process counters and exact output checks shared by the external test drivers."""
from pathlib import Path
import subprocess


def measure(binary, source, expected, *arguments):
    args = [str(source), *arguments] if isinstance(source, Path) else ["--expr", source]
    cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--",
           "/usr/bin/time", "-f", "peak=%M", str(binary),
           "--lang", "relay", *args]
    run = subprocess.run(cmd, text=True, capture_output=True, timeout=60, check=True)
    if run.stdout != expected:
        raise ValueError(f"{binary.name}: incorrect observation")
    stderr = run.stderr.splitlines()
    peak = next(int(line[5:]) for line in stderr if line.startswith("peak="))
    steps = next(int(line.split(",")[0]) for line in stderr if ",instructions:u," in line)
    return steps, peak
