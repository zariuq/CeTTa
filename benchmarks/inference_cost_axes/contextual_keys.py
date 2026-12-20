#!/usr/bin/env python3
"""Generate and check ordinary programs that exercise contextual index selection."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


PROFILES = {"he": ["he"], "he-dtt": ["he", "--profile", "he-dtt"], "petta": ["petta"]}
COUNTERS = ("match-position-index-lookup", "match-position-index-candidate",
            "match-position-index-build-occurrence", "match-nested-lead-build",
            "match-nested-lead-chosen", "space-occurrence-cursor-occurrence",
            "native-open-bound-probe", "match-position-index-alloc-bytes",
            "match-position-index-free-bytes", "eval-arena-alloc-bytes",
            "eval-arena-live-bytes-peak", "bindings-version-fork")


def workload(kind, width):
    """Return equations, query, static cardinality and a fresh live fact."""
    if kind == "compound":
        # A first literal binds a whole term. Its partner has its own
        # variable, resolved separately for each physical occurrence.
        facts = [f"(lit {i} (pos (p a{i} b{i})) ())" for i in range(width)]
        facts += [f"(lit {width+i} (neg (p a{i} $y)) (q $y))" for i in range(width)]
        pattern = "(, (lit $i (pos $key) ()) (lit $j (neg $key) $r))"
        extra = "(lit extra (neg (p a0 $z)) (q $z))"
        answer = width
    elif kind == "nested":
        facts = [f"(sample {i} (reading {i} {i % 7}) label)" for i in range(width)]
        pattern = "(sample 17 (reading $x 3) $tag)"
        extra = "(sample 17 (reading blue 3) new)"
        answer = 1
    elif kind == "rigid":
        facts = [f"(record {i} (outer (k{i % 29} $var) $var))" for i in range(width)]
        facts += [f"(unrelated {i})" for i in range(width)]
        pattern = "(record $x (outer (k3 blue) blue))"
        extra = "(record extra (outer (k3 blue) blue))"
        answer = len(range(3, width, 29))
    else:
        facts = [f"(row {i} (pair $x $x))" for i in range(width)]
        facts += [f"(enabled {i})" for i in range(0, width, 2)]
        # A stored variable can meet every enabled occurrence. This
        # forces the join to carry the scope of a fact into the next leg.
        facts.append("(row $id (pair red red))")
        pattern = "(, (row $i (pair red red)) (enabled $i))"
        extra = "(enabled 1)"
        answer = 2 * len(range(0, width, 2))
    if kind in ("joined", "compound"):
        template = "answer"
    else:
        facts.append("(= (emit-label $x) (tagged $x))")
        template = "(emit-label $x)"
    call = f"!(let $r (collapse (match &self {pattern} {template})) (size-atom $r))"
    return facts, call, answer, extra


def fixture(kind, width, visits, edits):
    program, call, count, extra = workload(kind, width)
    expected = []
    for i in range(visits):
        delta = 0
        if edits and i:
            action = "add-atom" if i % 2 else "remove-atom"
            fact = extra if edits == "related" else "(observer-note spare)"
            program.append(f"!({action} &self {fact})")
            expected.append(None)
            delta = (2 if kind == "joined" else 1) if edits == "related" and i % 2 else 0
        program.append(call)
        expected.append(count + delta)
    return "\n".join(program) + "\n", expected


def check(binary, profile, source, expected, stats):
    cmd = [binary.resolve(strict=True), "--lang", *PROFILES[profile]]
    if stats:
        cmd.append("--emit-runtime-stats")
    run = subprocess.run(cmd + ["/dev/stdin"], text=True, input=source, capture_output=True)
    errors = re.sub(r"^runtime-counter .*\n", "", run.stderr, flags=re.M)
    counters = dict(re.findall(r"^runtime-counter (\S+) (\d+)$", run.stderr, re.M))
    lines = [("true" if n is None else str(n)) if profile == "petta"
             else ("[()]" if n is None else f"[{n}]") for n in expected]
    if run.returncode or errors or run.stdout.splitlines() != lines:
        raise AssertionError((profile, run.returncode, lines[:8], run.stdout[:200], errors[:200]))
    return {k: int(counters[k]) for k in COUNTERS} if stats else {}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape", choices=("nested", "joined", "rigid", "compound"))
    parser.add_argument("--width", type=int, default=256)
    parser.add_argument("--visits", type=int, default=64)
    parser.add_argument("--edits", choices=("related", "unrelated"))
    parser.add_argument("--check", type=Path, help="check the generated program on this executable")
    parser.add_argument("--profile", choices=PROFILES)
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    if args.width < 18 or args.visits < 0:
        parser.error("width must be at least 18 and visits nonnegative")
    source, expected = fixture(args.shape, args.width, args.visits, args.edits)
    if args.check is None:
        print(source, end="")
        return
    for profile in ([args.profile] if args.profile else PROFILES):
        counters = check(args.check, profile, source, expected, args.stats)
        print(json.dumps({"profile": profile, "shape": args.shape, "width": args.width,
                          "visits": args.visits, "edits": args.edits,
                          "sha256": hashlib.sha256(source.encode()).hexdigest(),
                          "counters": counters}))


if __name__ == "__main__":
    main()
