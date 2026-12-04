#!/usr/bin/env python3
"""Benchmark CeTTa --lang python (Lower.module -> ISO C11 -> gcc -O2 -> dlopen,
and Machine.module via rulec) against CPython 3.15.2 with 100% stdout/exit parity."""

import os
import statistics
import subprocess
import sys
import tempfile
import time

CETTA = sys.argv[1] if len(sys.argv) > 1 else "./cetta"
CPYTHON = sys.argv[2] if len(sys.argv) > 2 else (
    "/home/aimama/aihub/scratch/cc-python-lang-20261113/cpython-3.15.2/bin/python3.15"
)

WORKLOADS = [
    ("empty", "pass\n"),
    ("loop_1k", "s = 0\nfor i in range(1000):\n    s += i\nprint(s)\n"),
    ("loop_100k", "s = 0\nfor i in range(100000):\n    s += i\nprint(s)\n"),
    ("while_100k", "i = 0\ns = 0\nwhile i < 100000:\n    s += i\n    i += 1\nprint(s)\n"),
    ("fn_500", "def f(x):\n    return x + 1\ns = 0\nfor i in range(500):\n    s += f(i)\nprint(s)\n"),
    ("fn_10k", "def f(x):\n    return x + 1\ns = 0\nfor i in range(10000):\n    s += f(i)\nprint(s)\n"),
    ("dict_1k", "d = {}\nfor i in range(1000):\n    d[i] = i * 2\ns = 0\nfor i in range(1000):\n    s += d[i]\nprint(s)\n"),
    ("dict_20k", "d = {}\nfor i in range(20000):\n    d[i] = i * 2\ns = 0\nfor i in range(20000):\n    s += d[i]\nprint(s)\n"),
    ("class_500",
     "class Point:\n"
     "    def __init__(self, x, y):\n"
     "        self.x = x\n"
     "        self.y = y\n"
     "    def total(self):\n"
     "        return self.x + self.y\n"
     "s = 0\n"
     "for i in range(500):\n"
     "    p = Point(i, i + 1)\n"
     "    s += p.total()\n"
     "print(s)\n"),
    ("class_10k",
     "class Point:\n"
     "    def __init__(self, x, y):\n"
     "        self.x = x\n"
     "        self.y = y\n"
     "    def total(self):\n"
     "        return self.x + self.y\n"
     "s = 0\n"
     "for i in range(10000):\n"
     "    p = Point(i, i + 1)\n"
     "    s += p.total()\n"
     "print(s)\n"),
    ("fib_25",
     "def fib(n):\n"
     "    if n <= 1:\n"
     "        return n\n"
     "    return fib(n - 1) + fib(n - 2)\n"
     "print(fib(25))\n"),
    ("gc_cycles",
     "class Node:\n"
     "    def __init__(self, v):\n"
     "        self.v = v\n"
     "        self.peer = None\n"
     "s = 0\n"
     "for i in range(10000):\n"
     "    a = Node(i)\n"
     "    b = Node(i + 1)\n"
     "    a.peer = b\n"
     "    b.peer = a\n"
     "    s += a.v\n"
     "print(s)\n"),
]


def run_once(cmd, env=None):
    t0 = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    dt = (time.perf_counter() - t0) * 1000.0
    return dt, p.returncode, p.stdout, p.stderr


def median_runs(cmd, n=5, env=None):
    times = []
    out_ref = None
    for _ in range(n):
        dt, rc, out, err = run_once(cmd, env=env)
        times.append(dt)
        out_ref = (rc, out, err)
    return statistics.median(times), out_ref


def main():
    with tempfile.TemporaryDirectory(prefix="cetta_py_bench_") as tmp:
        cache_dir = os.path.join(tmp, "cache")
        os.makedirs(cache_dir, exist_ok=True)
        env_lower = dict(os.environ, CETTA_PY_CACHE_DIR=cache_dir)
        env_mach = dict(os.environ, CETTA_PY_MODE="machine")

        hdr = (
            f"{'Workload':<12} | {'CPython (ms)':>12} | {'Lower cold':>10} | "
            f"{'Lower warm':>10} | {'Machine':>10} | {'Warm/CPy':>8} | {'Warm vs Mach':>12}"
        )
        print(hdr)
        print("-" * len(hdr))

        for name, code in WORKLOADS:
            path = os.path.join(tmp, f"{name}.py")
            with open(path, "w", encoding="utf-8") as f:
                f.write(code)

            t_cpy, (rc_c, out_c, err_c) = median_runs([CPYTHON, path], n=5)
            # Cold compile + run for Lower.module
            t_cold, rc_l0, out_l0, err_l0 = run_once([CETTA, "--lang", "python", path], env=env_lower)
            assert (rc_l0, out_l0, err_l0) == (rc_c, out_c, err_c), (
                f"PARITY FAIL cold {name}: {(rc_l0, out_l0, err_l0)} != {(rc_c, out_c, err_c)}"
            )
            # Warm cached dlopen runs (5-run median)
            t_warm, (rc_l, out_l, err_l) = median_runs([CETTA, "--lang", "python", path], n=5, env=env_lower)
            assert (rc_l, out_l, err_l) == (rc_c, out_c, err_c), (
                f"PARITY FAIL warm {name}: {(rc_l, out_l, err_l)} != {(rc_c, out_c, err_c)}"
            )
            # Machine.module (rulec CEK oracle, 3-run median on heavy loops)
            m_runs = 1 if name in ("loop_100k", "while_100k", "fib_25", "dict_20k", "class_10k", "gc_cycles") else 3
            t_mach, (rc_m, out_m, err_m) = median_runs([CETTA, "--lang", "python", path], n=m_runs, env=env_mach)
            assert (rc_m, out_m, err_m) == (rc_c, out_c, err_c), (
                f"PARITY FAIL machine {name}: {(rc_m, out_m, err_m)} != {(rc_c, out_c, err_c)}"
            )

            ratio_cpy = t_warm / t_cpy
            speedup = t_mach / t_warm
            print(
                f"{name:<12} | {t_cpy:12.2f} | {t_cold:10.2f} | "
                f"{t_warm:10.2f} | {t_mach:10.2f} | {ratio_cpy:7.2f}x | {speedup:11.1f}x"
            )
        print("PASS: 12/12 benchmarks verified with 100% triple-oracle stdout/stderr/exit parity.")


if __name__ == "__main__":
    main()
