#!/usr/bin/env python3
"""Compare exact scalar methods with the source and CeTTa's other native entries.

Process startup, preparing a fresh image, argument delivery, answering,
and printing answers are included. Each method uses a fresh process.
Route diagnostics are checked separately, outside the measurements.
"""
import argparse
import hashlib
import os
from pathlib import Path
import statistics
import subprocess

SUM = """(= (reading $x) (+ $x 3))
(= (sum-observations $n $total)
   (if (<= $n 0) $total (sum-observations (- $n 1) (+ (reading $n) $total))))"""
TREE = """(= (fib $n) (if (<= $n 1) $n (+ (fib (- $n 1)) (fib (- $n 2)))))"""
WIDE = """(= (scaled $n) (+ 1 (* $n 0)))"""


def fibonacci(n):
    x, y = 0, 1
    for _ in range(n):
        x, y = y, x+y
    return x


def experiments():
    for n in (16, 20000):
        yield f"sum{n}", SUM, f"(sum-observations {n} 0)", n*(n+1)//2 + 3*n, "native", n > 16
    yield "tree21", TREE, "(fib 21)", fibonacci(21), "native", True
    yield "wide", WIDE, "(scaled 4294967296)", 1, "declined", False


def measure(binary, mode, text, query, expected, verdict, hot, *, trace=False):
    lang = mode.split("-")[0]
    native = mode == "relay-native"
    policy = {"relay-source": "0", "relay-native": "0", "relay-auto": "work"}.get(mode, "eager")
    config = dict(os.environ, CETTA_PREPARED_PURE_NATIVE=policy,
                  CETTA_PREPARED_PURE_DEBUG="1" if trace else "0")
    if native:
        name, n, *extra = query[1:-1].split()
        form = " ".join((name, "x", *extra))
        source = f"{text}\n!(bind! &m (method:prepare (fn x ({form}))))\n!(&m {n})\n!(method:stats &m)"
        route = "1 0" if verdict == "native" else "0 1"
        want = ["[()]", f"[{expected}]", f"[(Executions {route} 0 {verdict})]"]
    else:
        source = f"{text}\n!{query}"
        want = [str(expected) if lang == "petta" else f"[{expected}]"]
    cmd = [str(binary), "--lang", lang, "-e", source]
    if not trace:
        cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--",
               "/usr/bin/time", "-f", "peak=%M", *cmd]
    run = subprocess.run(cmd, env=config, text=True, capture_output=True, timeout=60, check=True)
    if run.stdout.splitlines() != want:
        raise AssertionError((mode, want, run.stdout, run.stderr))
    if trace:
        if lang != "relay":
            if "register code lowered to native code" not in run.stderr:
                raise AssertionError((mode, "expected compilation", run.stderr))
        elif mode == "relay-eager" or (mode == "relay-auto" and hot):
            if f"relay equation: {verdict} " not in run.stderr:
                raise AssertionError((mode, "expected", verdict, run.stderr))
        elif "relay equation:" in run.stderr:
            raise AssertionError((mode, "unexpected promotion", run.stderr))
        return
    lines = run.stderr.splitlines()
    peak = next(int(line[5:]) for line in lines if line.startswith("peak="))
    cost = next(int(line.split(",")[0]) for line in lines if ",instructions:u," in line)
    return cost, peak


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    binary = opts.binary.resolve(strict=True)
    print(binary.name, hashlib.sha256(binary.read_bytes()).hexdigest())
    print("workload mode instructions peak_KiB")
    modes = ["relay-source", "relay-auto", "relay-eager", "relay-native", "he", "petta"]
    for case, *args in experiments():
        data = {m: [] for m in modes}
        for mode in modes:
            measure(binary, mode, *args, trace=True)
        for i in range(opts.repeat):
            for mode in modes[::1 if i % 2 == 0 else -1]:
                data[mode].append(measure(binary, mode, *args))
        for mode, samples in data.items():
            print(case, mode, *(statistics.median(c) for c in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
