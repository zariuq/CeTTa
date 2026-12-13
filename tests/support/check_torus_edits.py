#!/usr/bin/env python3
"""Compare every maintained reach occurrence after each directed link edit to fresh graph search."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess


EDITS = [(op, a, b) for op, arcs in [
    ("retract", [(0, 1), (1, 0), (109, 110), (110, 109)]),
    ("assert", [(109, 110), (110, 109), (0, 1), (1, 0)]),
] for a, b in arcs]
SOURCE = Path(__file__).resolve().parents[2] / "benchmarks" / "bench_support_view_torus.metta"


def graph():
    edges = set()
    def both(x, y):
        edges.update(((x, y), (y, x)))
    for r in range(10):
        for c in range(10):
            x = 10*r+c
            both(x, 10*r+(c+1)%10)
            both(x, 10*((r+1)%10)+c)
    for k in range(20):
        both(0 if k == 0 else 99+k, 100+k)
    return edges


def closure(edges):
    successors = [set() for _ in range(120)]
    for x, y in edges:
        successors[x].add(y)
    result = set()
    for x in range(120):
        # A nonempty path is required, even for reach(x,x).
        seen = set(successors[x])
        todo = list(seen)
        while todo:
            new = successors[todo.pop()] - seen
            todo.extend(new)
            seen.update(new)
        result.update((x, y) for y in seen)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary", type=Path)
    ap.add_argument("--timeout", type=float, help="optional timeout per process in seconds")
    opts = ap.parse_args()
    binary = opts.binary.resolve(strict=True)
    env = {**os.environ, "CETTA_SUPPORT_TRACE": "1"}
    # A relocated executable without its library can fall back to the much
    # slower declarative view. Establish the intended route before the torus.
    probe = ("!(import! &self (library lib_transform)) "
             "!(let* (($s (new-space)) ($_ (add-atom $s (a))) "
             "($h (view:open $s ((rule r (read (a)) (make (b))))))) (view:retract $h (a)))")
    admission = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", probe],
                               env=env, capture_output=True, text=True, timeout=opts.timeout, check=True)
    if "view:retract answered" not in admission.stderr:
        raise ValueError(f"native view not admitted by this binary: {admission.stderr[-500:]}")
    template = SOURCE.read_text()
    marker = "; Timed edit sequence\n"
    if template.count(marker) != 1:
        raise ValueError("benchmark setup boundary missing or ambiguous")
    setup = template.split(marker)[0]
    lines = [setup, "!(let* (($h (view:open &net (rules)))"]
    edges = graph()
    for i in range(len(EDITS) + 1):
        if i:
            op, a, b = EDITS[i-1]
            tag = "removed" if op == "retract" else "added"
            lines.append(f"(({tag} $delta{i}) (view:{op} $h (link {a} {b})))")
            lines.append(f"($_note{i} (println! (edited {i})))")
        # No sort/dedup at the host boundary; compare unordered occurrences below.
        lines.append(f"($_snapshot{i} (let $pairs{i} (collapse (match &net (reach $x $y) (reach $x $y))) "
                     f"(println! (routes-at {i} $pairs{i}))))")
    lines.append(") all-edits-checked)")
    proc = subprocess.run([binary, "--lang", "petta", "--profile", "extended",
                           "-e", "\n".join(lines)], capture_output=True, text=True, check=True,
                          env=env, timeout=opts.timeout)
    if sum("view:retract answered" in s for s in proc.stderr.splitlines()) != 4 or (
            sum("view:assert answered" in s for s in proc.stderr.splitlines()) != 4):
        raise ValueError("native view did not acknowledge all eight edits: "
                         f"{proc.stderr[-500:]!r}; output tail {proc.stdout[-400:]!r}")
    receipts = [int(i) for i in re.findall(r"^\(edited (\d+)\)$", proc.stdout, re.M)]
    if receipts != list(range(1, 9)):
        raise ValueError(f"unexpected edit receipts: {receipts}")
    snapshots = re.findall(r"^\(routes-at (\d+) \((.*)\)\)$", proc.stdout, re.M)
    if [int(i) for i, _ in snapshots] != list(range(9)):
        raise ValueError("missing, repeated, or reordered observation")
    pat = re.compile(r"\(reach (\d+) (\d+)\)")
    for step, text in snapshots:
        i = int(step)
        if i > 0:
            op, a, b = EDITS[i-1]
            if op == "retract":
                edges.remove((a, b))
            else:
                edges.add((a, b))
        if pat.sub("", text).strip():
            raise ValueError(f"unexpected payload at edit {i}")
        got = Counter((int(a), int(b)) for a, b in pat.findall(text))
        want = Counter(closure(edges))
        if got != want:
            raise ValueError(f"edit {i}: extra {list((got-want).items())[:3]}, "
                             f"missing {list((want-got).items())[:3]}")
        print(f"edit {i}: {len(want)} routes, exact occurrences")


if __name__ == "__main__":
    main()
