#!/usr/bin/env python3
"""Verify that runtime/generated/python/core_analysis_v1.tcalc (lowered from
langdef/python/CoreAnalysis.metta via langdef-compile tcalc-direct) executes in
CeTTa's tcalc engine on real Python 3.15 Core-IR terms emitted by `cetta --lang
python --stage core` and produces the exact expected compilation/fast-call
analysis facts."""

import os
import subprocess
import sys
import tempfile


def extract_c_codes(sexp: str):
    """Extract all `(c:code ...)` subterms (top-level and nested) with name."""
    out = []
    i = 0
    needle = "(c:code "
    n = len(sexp)
    while True:
        pos = sexp.find(needle, i)
        if pos < 0:
            break
        depth = 0
        in_str = False
        esc = False
        j = pos
        while j < n:
            ch = sexp[j]
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        term = sexp[pos : j + 1]
                        # Name is first quoted string right after "(c:code "
                        q1 = term.find('"', len(needle))
                        q2 = term.find('"', q1 + 1)
                        name = term[q1 + 1 : q2] if q1 >= 0 and q2 >= 0 else "?"
                        out.append((name, term))
                        break
            j += 1
        i = pos + len(needle)
    return out


def run_tcalc_analysis(cetta: str, tcalc_prog: str, code_term: str) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".tcalc", delete=False) as tf:
        tf.write(tcalc_prog)
        tf.write(f"\n(demand (core-analyze:code:10 {code_term}))\n")
        tp = tf.name
    try:
        out = subprocess.check_output([cetta, "--lang", "tcalc", tp], text=True)
    finally:
        os.unlink(tp)
    for line in out.splitlines():
        if "(value (core-analyze:code:10 " in line:
            idx = line.rfind("(core-info ")
            if idx >= 0:
                # Extract balanced (core-info ...)
                depth = 0
                for k in range(idx, len(line)):
                    if line[k] == "(":
                        depth += 1
                    elif line[k] == ")":
                        depth -= 1
                        if depth == 0:
                            return line[idx : k + 1]
    raise RuntimeError(f"tcalc produced no core-info value:\n{out[-400:]}")


def main() -> int:
    cetta = sys.argv[1] if len(sys.argv) > 1 else "./cetta"
    tcalc_path = sys.argv[2] if len(sys.argv) > 2 else "runtime/generated/python/core_analysis_v1.tcalc"
    tcalc_prog = open(tcalc_path).read()

    source = """\
def fib(n):
    if n <= 1:
        return n
    return fib(n - 1) + fib(n - 2)

def sum_loop(n):
    s = 0
    for i in range(n):
        s += i
    return s

def safe_div(a, b):
    try:
        return a // b
    except ZeroDivisionError:
        return 0

def make_adder(k):
    def add(x):
        return x + k
    return add

def varargs(a, *rest):
    return a

def kwonly(a, *, b=1):
    return a + b

def gen(n):
    for i in range(n):
        yield i

class Point:
    def __init__(self, x, y):
        self.x = x
        self.y = y
"""
    expected = {
        # (name): (core-info KIND HAS-CELLS HAS-EH HAS-LOOP HAS-YIELD FAST-CALL)
        "<module>": "(core-info (k-mod) (no) (no) (no) (no) (no))",
        "fib": "(core-info (k-fn) (no) (no) (no) (no) (yes))",
        "sum_loop": "(core-info (k-fn) (no) (no) (yes) (no) (yes))",
        "safe_div": "(core-info (k-fn) (no) (yes) (no) (no) (yes))",
        "make_adder": "(core-info (k-fn) (yes) (no) (no) (no) (no))",
        "add": "(core-info (k-fn) (yes) (no) (no) (no) (no))",
        "varargs": "(core-info (k-fn) (no) (no) (no) (no) (no))",
        "kwonly": "(core-info (k-fn) (no) (no) (no) (no) (no))",
        "gen": "(core-info (k-gen) (no) (no) (yes) (yes) (no))",
        "Point": "(core-info (k-cls) (yes) (no) (no) (no) (no))",
        "__init__": "(core-info (k-fn) (no) (no) (no) (no) (yes))",
    }

    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False) as sf:
        sf.write(source)
        sp = sf.name
    try:
        core = subprocess.check_output([cetta, "--lang", "python", "--stage", "core", sp], text=True).strip()
    finally:
        os.unlink(sp)

    codes = extract_c_codes(core)
    seen = {}
    for name, term in codes:
        if name in expected and name not in seen:
            got = run_tcalc_analysis(cetta, tcalc_prog, term)
            seen[name] = got
            if got != expected[name]:
                print(f"FAIL {name}: got {got}, expected {expected[name]}", file=sys.stderr)
                return 1
            print(f"  OK {name:12s} -> {got}")

    missing = set(expected) - set(seen)
    if missing:
        print(f"FAIL missing code units: {sorted(missing)}", file=sys.stderr)
        return 1
    print(f"PASS: core_analysis_v1.tcalc verified on {len(seen)}/{len(expected)} Python Core-IR code units")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
